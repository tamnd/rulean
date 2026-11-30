//! The `addDecl` and the term functions of the in-process kernel (spec 09.6.2 and 09.6.4).
//!
//! `Kernel::add_decl` has the contract of `lean_add_decl` of the C++ kernel. It takes a Lean `Kernel.Environment` and a `Declaration` object, checks the declaration with rulean, and gives an `Except Kernel.Exception Kernel.Environment` object. It uses only the functions that Lean exports, so it works with the Lean runtime of `rt`.
//!
//! The call makes a new checker. It mirrors the constants that the check can use from the Lean environment (`lean_environment_find`): the constants that the declaration refers to, the constants that their types and values refer to, the families of the inductive types, and the constants that the checker knows by name. A partial mirror is not sound, because a check can accept a declaration when a constant that it needs is not there. For example, a positivity check cannot see an occurrence behind a definition that it cannot unfold.
//!
//! The kernel keeps the mirror between the calls of a thread (spec 09.6.3). Each constant of the mirror keeps a reference to its `ConstantInfo` object, so the runtime cannot free the object or change it in place, and an object at the same address is the same constant. Each call walks the constants that the check can use and finds each one in the Lean environment. A constant with the same object is not converted again. If a constant that the walk finds is in the mirror and is not the same constant in the Lean environment, or if only the mirror has the quotient, the call makes a new mirror. The checker of the mirror has no session, so the heartbeats of a declaration do not depend on the earlier calls.
//!
//! If rulean accepts the declaration, the call adds the new constants to the Lean environment with `lean_environment_add`. If rulean rejects it, the call gives the `Kernel.Exception` constructor of the C++ kernel (spec 09.6.4). A declaration with a metavariable or a free variable gives `declHasMVars` or `declHasFVars`. The errors that the C++ kernel gives as `other` also give `other`. No code of the C++ kernel throws `exprTypeMismatch`, so rulean does not give it. An exception with a local context has the free variables in scope at the fault. A free variable that the check makes gets the name `_kernel_fresh.N`.
//!
//! `max_heartbeat` is the heartbeat limit of the checker (spec 09.6.4). The C++ kernel counts one heartbeat for each call of `infer_type_core`, `whnf_core` and `is_def_eq_core`, and the checker counts one at the same functions. The C++ count is for each thread and starts at 0 at the start of a task, but the count of rulean starts at 0 for each declaration. `max_rec_depth` is the `maxRecDepth` of the call. The checker stops with `deepRecursion` if the depth of the three functions is above 16 times this value, as `scope_rec_depth` of the C++ kernel does. The term functions have no heartbeat limit and no depth limit, because the C++ functions use the limits of the thread and Lean does not export them.
//!
//! With a cancel token, the check runs on a new thread, and the calling thread reads the token each millisecond (spec 09.6.4). If the token is set, the call gives `interrupted` at once. The check continues on its thread until it stops, and its result is discarded. The C++ kernel reads the token at each heartbeat, so it can stop in the middle of a check, but the checker of rulean has no point at which it can stop. Without a token, the check runs on the calling thread.
//!
//! `Kernel::elab_add_decl` and `Kernel::elab_add_decl_without_checking` have the contracts of `lean_elab_add_decl` and `lean_elab_add_decl_without_checking`, which the elaborator calls. They take a `Lean.Environment`, use `add_decl` or `add_decl_without_checking` on its kernel environment, and give the new kernel environment to `updateBaseAfterKernelAdd`, as the C++ functions do.
//!
//! `Kernel::is_def_eq`, `Kernel::whnf` and `Kernel::check` have the contracts of `lean_kernel_is_def_eq`, `lean_kernel_whnf` and `lean_kernel_check`. They take a `Lean.Environment`, a `LocalContext` and terms. The call converts the local context and the terms, mirrors the constants that they refer to, and runs the checker in the local context. A result term goes back to Lean with the `FVarId` of each free variable.
//!
//! This module, `rt`, `live` and `export` are the only modules of the crate with `unsafe` code (spec 12).

#![allow(unsafe_code)]

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::ffi::CStr;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc::{self, RecvTimeoutError};
use std::time::{Duration, Instant};

use rulean_core::conv::Engine;
use rulean_core::env::{ConstInfo, ConstKind, Env};
use rulean_core::expr;
use rulean_core::source::Source;
use rulean_core::tc::{ErrorKind, Fault, NAT_MAX_BYTES};
use rulean_format::{Decl, Safety};
use rulean_store::{BinderInfo, Expr, ExprId, NameId, Raw, Store};

use crate::conv::{self, Converter, Far, HashMap, HashSet};
use crate::heap::{Heap, boxed};
use crate::live::LiveHeap;
use crate::make::{Encoder, Make};
use crate::rt::{LeanMake, Runtime};
use crate::{Fault as ConvFault, FaultKind};

type Find = unsafe extern "C" fn(u64, u64) -> u64;
type Add = unsafe extern "C" fn(u64, u64) -> u64;
type QuotInit = unsafe extern "C" fn(u64) -> u8;
type MarkQuot = unsafe extern "C" fn(u64) -> u64;
type ToKernel = unsafe extern "C" fn(u64) -> u64;
type UpdateBase = unsafe extern "C" fn(u64, u64) -> u64;
type GetDiag = unsafe extern "C" fn(u64) -> u64;
type DiagEnabled = unsafe extern "C" fn(u64) -> u8;
type RecordUnfold = unsafe extern "C" fn(u64, u64) -> u64;
type SetDiag = unsafe extern "C" fn(u64, u64) -> u64;

/// The operation of a term function.
#[derive(Clone, Copy)]
enum TermOp {
    IsDefEq,
    Whnf,
    Check,
}

/// The verdict of a kernel function: it accepts, or it gives the `Kernel.Exception` constructor with the tag.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// The function gives `Except.ok`.
    Ok,
    /// The function gives `Except.error` with the constructor of this tag.
    Err(u64),
}

/// The result of a term function, before it is an object.
enum Out {
    Bool(bool),
    Expr(ExprId),
}

/// The tags of `Kernel.Exception` of Lean v4.36.0.
const UNKNOWN_CONSTANT: u8 = 0;
const ALREADY_DECLARED: u8 = 1;
const DECL_TYPE_MISMATCH: u8 = 2;
const DECL_HAS_MVARS: u8 = 3;
const DECL_HAS_FVARS: u8 = 4;
const FUN_EXPECTED: u8 = 5;
const TYPE_EXPECTED: u8 = 6;
const LET_TYPE_MISMATCH: u8 = 7;
const APP_TYPE_MISMATCH: u8 = 9;
const INVALID_PROJ: u8 = 10;
const THM_TYPE_IS_NOT_PROP: u8 = 11;
const OTHER: u8 = 12;
const DETERMINISTIC_TIMEOUT: u64 = 13;
const EXCESSIVE_MEMORY: u64 = 14;
const DEEP_RECURSION: u64 = 15;
const INTERRUPTED: u64 = 16;

/// The stack size of the thread of a check with a cancel token. A check of a large term goes deep, and the command line tool gives its threads the same size.
const CHECK_STACK_BYTES: usize = 1 << 30;

/// The interval at which the calling thread reads the cancel token during a check.
const POLL: Duration = Duration::from_millis(1);

/// The level metavariables of a term call, as `Converter::level_mvars` gives them, and the far free variables of the call, as `Converter::far_fvars` gives them.
type TermVars = (Vec<(NameId, u64)>, Far);

/// A rejection, before it is a `Kernel.Exception` object.
enum Exc {
    Unknown(NameId),
    Already(NameId),
    ThmNotProp(NameId, ExprId),
    /// `declTypeMismatch`: the `Declaration` object of the call, which the call borrows, and the type of the value. The exception takes a new reference to the object.
    DeclType(u64, ExprId),
    /// `declHasMVars` or `declHasFVars`: the tag, and the `Name` object and the `Expr` object of the part of the declaration, which the call borrows. The exception takes a new reference to each object.
    DeclVars(u8, u64, u64),
    /// A kind with a local context: the tag, the name of the `let` for `letTypeMismatch`, the terms of the other fields, and the local context of the checker. For a term function, `base` is the `LocalContext` object of the call, which the call borrows, and the number of declarations of `locals` that come from it. The local context of the exception is then `base` with the other declarations of `locals`, so it keeps the declarations that the conversion skips.
    Lctx {
        tag: u8,
        name: Option<NameId>,
        terms: Vec<ExprId>,
        locals: Vec<Local>,
        base: Option<(u64, usize)>,
        /// The level metavariables and the far free variables of the call. The box keeps `Exc` small.
        vars: Box<TermVars>,
    },
    Timeout,
    Memory,
    DeepRecursion,
    Interrupted,
    Other(String),
}

/// A free variable of the local context of an exception.
struct Local {
    /// The `FVarId`.
    id: NameId,
    user: NameId,
    info: BinderInfo,
    ty: ExprId,
    value: Option<ExprId>,
    /// True if the free variable is in scope. The local context of the exception has only the free variables in scope, as in the C++ kernel. The other free variables keep their `FVarId`, because the terms can refer to them.
    live: bool,
}

/// A part of an exception that the encoder makes.
#[derive(Clone, Copy)]
enum Part {
    Name(NameId),
    Term(ExprId),
}

/// The largest memory of a mirror in bytes. Above it, the next call makes a new mirror, because the store keeps the terms of each declaration.
const MAX_MIRROR_BYTES: usize = 2 << 30;

/// The number of steps that the lazy walk before a check goes from the names of the declaration. With 0, the walk converts only these names, and the mirror converts each other constant at its first lookup (spec perf/06.4). An earlier form used 3 steps, because a lookup that did not agree made the check run again. Since the lookup at first use, the check does not run again, so a step of the walk only converts constants that the check can leave unused.
const PRELOAD_DEPTH: u32 = 0;

/// The number of steps that a walk of the source goes from a name that the check looks up (`Kernel::load`, spec perf/06.2). The check does not run again after a lookup, so the walk converts only the constants that the check uses.
const LOAD_DEPTH: u32 = 0;

/// The largest number of passes of one `add_decl` call. A pass runs again only after a new mirror, so this is a guard only.
const MAX_PASSES: u32 = 4;

/// The checker of a mirror, with the source of `add_decl`.
type Checker = rulean_core::tc::Checker<Lookup>;

/// The source of the checker of a mirror (spec perf/06.2). During a check of `add_decl`, the checker gives each name that is not known to it, and it makes the mirror agree with the Lean environment of the call for the name (`Kernel::load`). On the calling thread, `kernel` and `state` are the addresses of the kernel and of the state of the call. On a worker thread of `check_with_token`, `remote` sends the name to the calling thread and waits for its answer. Outside a check, the source of the environment is off, and the checker does not use this.
#[derive(Debug, Default)]
pub(crate) struct Lookup {
    kernel: usize,
    state: usize,
    remote: Option<Remote>,
}

/// The channels of a check on a worker thread: the messages to the calling thread, and the answers of the calling thread.
#[derive(Debug)]
struct Remote {
    tx: mpsc::Sender<Msg>,
    rx: mpsc::Receiver<()>,
}

/// A message of a worker thread to the calling thread: the result of the check, or a name for the source with the addresses of the store and of the environment of the checker.
enum Msg {
    Done(Box<Checked>),
    Load(usize, usize, NameId),
}

/// The state of the source during a check of `add_decl`: the Lean environment of the call, the number of constants before the check, and the parts of the mirror that a walk uses. `fault` is the first walk that did not succeed.
struct LoadState {
    env: u64,
    before: usize,
    origin: BTreeMap<u32, Entry>,
    fixed: HashSet<u32>,
    cache: conv::Cache,
    fault: Option<Miss>,
}

impl Source for Lookup {
    fn load(&mut self, st: &mut Store, env: &mut Env, n: NameId) {
        if let Some(r) = &self.remote {
            let st = st as *mut Store as usize;
            let e = env as *mut Env as usize;
            // The calling thread uses the store and the environment while this thread waits. If the calling thread stopped the call, the check stops.
            if r.tx.send(Msg::Load(st, e, n)).is_err() || r.rx.recv().is_err() {
                env.mark_known(n);
                env.set_missed();
            }
            return;
        }
        if self.kernel == 0 || self.state == 0 {
            env.mark_known(n);
            env.set_missed();
            return;
        }
        // SAFETY: `add_decl` sets the addresses for the time of the check on its thread, and it does not use the kernel or the state in another way during the check.
        unsafe {
            let k = &*(self.kernel as *const Kernel<'static>);
            k.load(&mut *(self.state as *mut LoadState), st, env, n);
        }
    }
}

/// A constant of the mirror: the `ConstantInfo` object of the Lean environment and the constants that it refers to. The mirror of `add_decl` loads a constant only when a check looks it up, so its entries do not keep the constants that they refer to. The entry owns one reference to the object, so the runtime cannot free the object or change it in place. Thus an object at the same address is the same constant.
#[derive(Debug)]
struct Entry {
    ci: u64,
    refs: Vec<NameId>,
}

/// The mirror of the kernel environment (spec 09.6.3): a checker and the origin of each constant of its environment, by the index of its name. The checker has no session, so a check does not depend on the earlier checks, and the heartbeats of a declaration are always the same.
#[derive(Debug)]
struct Mirror {
    chk: Checker,
    origin: BTreeMap<u32, Entry>,
    /// The constants that the checker knows by name, from the last walk. The checker reads some of them only one time, for example a pin, so the mirror does not replace or remove them.
    fixed: HashSet<u32>,
    /// The handles of the persistent objects that the conversions into the store of the checker made (spec 09.6.3).
    cache: conv::Cache,
}

impl Mirror {
    fn new() -> Mirror {
        let mut chk = Checker::with_source(Store::new(), Lookup::default());
        chk.kernel_api = true;
        chk.nat_max = nat_max();
        chk.sess.on = false;
        // Engine F does the conversion only. Row O6 of spec 05.7.3 has no lemma, so engine F inference does not run in-process (spec perf/06.3).
        chk.f_infer_on = false;
        Mirror {
            chk,
            origin: BTreeMap::new(),
            fixed: HashSet::default(),
            cache: conv::Cache::default(),
        }
    }
}

/// The mirrors of `add_decl` that the kernels of a process share (spec 09.6.3). A call takes a mirror from the pool, or makes a new mirror if the pool is empty, and gives it back after the call. Thus the process has one mirror for each call that runs at the same time, and not one mirror for each thread. The mirrors of a pool move between threads, so a kernel with a pool marks each `ConstantInfo` object that a mirror keeps as shared between threads (`lean_mark_mt`).
#[derive(Debug, Default)]
pub struct MirrorPool {
    mirrors: Mutex<Vec<Mirror>>,
}

impl MirrorPool {
    /// An empty pool.
    pub const fn new() -> MirrorPool {
        MirrorPool {
            mirrors: Mutex::new(Vec::new()),
        }
    }
}

/// The reason that the mirror cannot be used.
enum Miss {
    /// A constant of the mirror is not the constant of the Lean environment.
    Stale,
    /// A constant of the Lean environment cannot be converted.
    Fault(String),
}

/// The counts of the mirror of a kernel.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MirrorStats {
    /// The constants that the mirror converted from Lean objects.
    pub converted: u64,
    /// The constants that the mirror had already, with the same object.
    pub reused: u64,
    /// The times that the kernel made a new mirror, because a constant that the checker knows by name was not the constant of the Lean environment, or because only the mirror had the quotient.
    pub rebuilds: u64,
    /// The constants of the mirror that the Lean environment had with a different object, and that the mirror converted again.
    pub replaced: u64,
    /// The constants of the mirror that the Lean environment did not have, and that the mirror removed.
    pub removed: u64,
    /// The checks that ran again, because a lookup of the check before did not agree with the Lean environment.
    pub rechecks: u64,
}

/// The times of the `add_decl` calls of all the threads since the start of the process, in nanoseconds (spec 09.6.3). The kernel always measures them, because the cost of a clock read is small in comparison with a call.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Timing {
    /// The calls of `add_decl`.
    pub decls: u64,
    /// The conversion of the `Declaration` objects into the store.
    pub decl_ns: u64,
    /// The walk of the constants that the check can use, and the conversion of the constants that the mirror does not have.
    pub mirror_ns: u64,
    /// The part of `mirror_ns` that converts the constants that the mirror does not have. For the imported constants, this is once for each thread and each new mirror.
    pub import_ns: u64,
    /// The checks of rulean.
    pub check_ns: u64,
    /// The objects of the results: the new constants, the diagnostics and the exceptions.
    pub result_ns: u64,
    /// The calls of the C++ kernel in the dual-kernel build (`Kernel::dual_add`).
    pub cpp_ns: u64,
    /// The constants that the walks of `add_decl` converted, and the constants that they found in the mirror with the same object. The walks of the term functions are not in these counts.
    pub converted: u64,
    pub reused: u64,
    /// The constants that the walks of the mirror replaced or removed, and the new mirrors after a stale constant. See `MirrorStats`.
    pub replaced: u64,
    pub removed: u64,
    pub rebuilds: u64,
    /// The checks that ran again. See `MirrorStats`.
    pub rechecks: u64,
    /// The names that the checks gave to the source of the mirror (`Kernel::load`, spec perf/06.2), and the time of these calls. The time is a part of `check_ns`.
    pub loads: u64,
    pub load_ns: u64,
    /// The part of `check_ns` in the checks that ran again.
    pub recheck_ns: u64,
}

impl Timing {
    /// One line with the times in milliseconds. If the C++ kernel has a time, the line also has the conversion of the declarations and of the results as a percentage of the time of the C++ kernel, the same percentage with the walk of the mirror, and the same percentage with all of the mirror.
    pub fn report(&self) -> String {
        let ms = |ns: u64| ns as f64 / 1e6;
        let mut r = format!(
            "rulean-ffi timing: {} declarations, declarations {:.1} ms, mirror {:.1} ms (conversion {:.1} ms, {} converted, {} reused, {} replaced, {} removed, {} rebuilds), check {:.1} ms ({} rechecks, {:.1} ms in the checks that ran again, {} lookups of the source, {:.1} ms in the source), results {:.1} ms, C++ kernel {:.1} ms",
            self.decls,
            ms(self.decl_ns),
            ms(self.mirror_ns),
            ms(self.import_ns),
            self.converted,
            self.reused,
            self.replaced,
            self.removed,
            self.rebuilds,
            ms(self.check_ns),
            self.rechecks,
            ms(self.recheck_ns),
            self.loads,
            ms(self.load_ns),
            ms(self.result_ns),
            ms(self.cpp_ns)
        );
        if self.cpp_ns > 0 {
            let conv = (self.decl_ns + self.result_ns) as f64;
            let walk = self.mirror_ns.saturating_sub(self.import_ns) as f64;
            let pct = |x: f64| 100.0 * x / self.cpp_ns as f64;
            r.push_str(&format!(
                ", conversion {:.1}% of the C++ kernel, {:.1}% with the walk, {:.1}% with the mirror",
                pct(conv),
                pct(conv + walk),
                pct(conv + self.mirror_ns as f64)
            ));
        }
        r
    }
}

static T_DECLS: AtomicU64 = AtomicU64::new(0);
static T_DECL: AtomicU64 = AtomicU64::new(0);
static T_MIRROR: AtomicU64 = AtomicU64::new(0);
static T_IMPORT: AtomicU64 = AtomicU64::new(0);
static T_CHECK: AtomicU64 = AtomicU64::new(0);
static T_RESULT: AtomicU64 = AtomicU64::new(0);
static T_CPP: AtomicU64 = AtomicU64::new(0);

/// The engine of the in-process kernel. It is engine F, which tries engine F first and then engine R for each definitional equality query, as the default of `rulean check`. If the environment variable `RULEAN_ENGINE` is `R`, it is engine R only, for a measurement. The kernel reads the variable one time (spec perf/06.3).
fn engine() -> Engine {
    static ENGINE: std::sync::OnceLock<Engine> = std::sync::OnceLock::new();
    *ENGINE.get_or_init(|| engine_of(std::env::var_os("RULEAN_ENGINE").as_deref()))
}

/// The engine for the value `v` of `RULEAN_ENGINE`: engine R for `R`, and engine F for each other value and for a variable that is not set.
pub fn engine_of(v: Option<&std::ffi::OsStr>) -> Engine {
    if v.is_some_and(|v| v == "R") {
        Engine::R
    } else {
        Engine::F
    }
}

/// The bound in bytes of a `Nat` literal of the in-process kernel. The C++ kernel reads `LEAN_NAT_MAX_SIZE` one time when it starts (`read_nat_size_env`), and rulean reads it one time before the first mirror (spec 09.6.4).
fn nat_max() -> u64 {
    static MAX: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    *MAX.get_or_init(|| {
        let v = std::env::var_os("LEAN_NAT_MAX_SIZE");
        nat_max_size(v.as_ref().map(|v| v.to_str()))
    })
}

/// The bound of the value `v` of `LEAN_NAT_MAX_SIZE`, as `read_nat_size_env` reads it with `strtoull` in base 10. `None` is a variable that is not set, and `Some(None)` is a value that is not UTF-8. The value can have white space and a sign before the digits. A negative value wraps, and a value above `u64::MAX` gives `u64::MAX`, as in `strtoull`. A value with no digits, or with a character after the digits, gives the default bound `NAT_MAX_BYTES`.
pub fn nat_max_size(v: Option<Option<&str>>) -> u64 {
    let Some(Some(s)) = v else {
        return NAT_MAX_BYTES;
    };
    let t = s.trim_start_matches([' ', '\t', '\n', '\x0b', '\x0c', '\r']);
    let (neg, d) = match t.as_bytes().first() {
        Some(b'-') => (true, &t[1..]),
        Some(b'+') => (false, &t[1..]),
        _ => (false, t),
    };
    if d.is_empty() || !d.bytes().all(|b| b.is_ascii_digit()) {
        return NAT_MAX_BYTES;
    }
    match d.parse::<u64>() {
        Ok(n) if neg => n.wrapping_neg(),
        Ok(n) => n,
        Err(_) => u64::MAX,
    }
}

/// The file of the environment variable `RULEAN_DUAL_BEATS`, if it has a path. The dual-kernel build appends a line with the heartbeats of rulean, the heartbeats of the C++ kernel and the name for each declaration that the two kernels accept (`Kernel::dual_add`, spec 09.6.4).
fn beats_log() -> Option<&'static Mutex<std::fs::File>> {
    static LOG: std::sync::OnceLock<Option<Mutex<std::fs::File>>> = std::sync::OnceLock::new();
    LOG.get_or_init(|| {
        let path = std::env::var_os("RULEAN_DUAL_BEATS").filter(|p| !p.is_empty())?;
        let f = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)
            .ok()?;
        Some(Mutex::new(f))
    })
    .as_ref()
}
static T_CONVERTED: AtomicU64 = AtomicU64::new(0);
static T_REUSED: AtomicU64 = AtomicU64::new(0);
static T_REPLACED: AtomicU64 = AtomicU64::new(0);
static T_REMOVED: AtomicU64 = AtomicU64::new(0);
static T_REBUILDS: AtomicU64 = AtomicU64::new(0);
static T_RECHECKS: AtomicU64 = AtomicU64::new(0);
static T_LOADS: AtomicU64 = AtomicU64::new(0);
static T_LOAD: AtomicU64 = AtomicU64::new(0);
static T_RECHECK: AtomicU64 = AtomicU64::new(0);

/// Adds the time since `t` to the counter `c`, and gives the time in nanoseconds.
fn add_time(c: &AtomicU64, t: Instant) -> u64 {
    let ns = u64::try_from(t.elapsed().as_nanos()).unwrap_or(u64::MAX);
    c.fetch_add(ns, Ordering::Relaxed);
    ns
}

/// The times of the `add_decl` calls of all the threads since the start of the process.
pub fn timing() -> Timing {
    let get = |c: &AtomicU64| c.load(Ordering::Relaxed);
    Timing {
        decls: get(&T_DECLS),
        decl_ns: get(&T_DECL),
        mirror_ns: get(&T_MIRROR),
        import_ns: get(&T_IMPORT),
        check_ns: get(&T_CHECK),
        result_ns: get(&T_RESULT),
        cpp_ns: get(&T_CPP),
        converted: get(&T_CONVERTED),
        reused: get(&T_REUSED),
        replaced: get(&T_REPLACED),
        removed: get(&T_REMOVED),
        rebuilds: get(&T_REBUILDS),
        rechecks: get(&T_RECHECKS),
        recheck_ns: get(&T_RECHECK),
        loads: get(&T_LOADS),
        load_ns: get(&T_LOAD),
    }
}

/// The in-process kernel on a Lean runtime.
#[derive(Debug)]
pub struct Kernel<'a> {
    rt: &'a Runtime,
    h: LiveHeap,
    find: Find,
    add: Add,
    quot_init: QuotInit,
    mark_quot: MarkQuot,
    to_kernel: ToKernel,
    update_base: UpdateBase,
    get_diag: GetDiag,
    diag_enabled: DiagEnabled,
    record_unfold: RecordUnfold,
    set_diag: SetDiag,
    /// The mirror of `add_decl`, if the kernel has no pool. A call takes it and puts it back.
    cache: RefCell<Option<Mirror>>,
    /// The pool of mirrors that the kernel shares with other kernels (`Kernel::share_mirrors`).
    pool: Option<&'a MirrorPool>,
    stats: Cell<MirrorStats>,
    /// The heartbeats and the name of the last declaration of `add_decl`, if the file of `RULEAN_DUAL_BEATS` is open (`beats_log`).
    last: RefCell<Option<(u64, String)>>,
}

/// The function `name` of the runtime with the type `F`.
///
/// # Safety
///
/// `F` is the type of the Lean function, as a function pointer.
unsafe fn func<F: Copy>(rt: &Runtime, name: &CStr) -> Result<F, String> {
    let p = rt
        .symbol(name)
        .ok_or_else(|| format!("the Lean runtime has no {name:?}"))?;
    assert_eq!(size_of::<F>(), size_of::<*mut std::ffi::c_void>());
    // SAFETY: the caller gives the type of the function, and a function pointer has the size of a data pointer.
    Ok(unsafe { std::mem::transmute_copy::<*mut std::ffi::c_void, F>(&p.as_ptr()) })
}

impl<'a> Kernel<'a> {
    /// Finds the environment functions of the runtime.
    ///
    /// # Safety
    ///
    /// `rt` is the runtime of Lean v4.36.0, and the objects that the caller gives to `add_decl` stay alive during the call.
    pub unsafe fn new(rt: &'a Runtime) -> Result<Kernel<'a>, String> {
        // SAFETY: these are the types of the exported Lean functions of v4.36.0. An exported function consumes its object arguments.
        unsafe {
            Ok(Kernel {
                rt,
                h: LiveHeap::new(),
                find: func(rt, c"lean_environment_find")?,
                add: func(rt, c"lean_environment_add")?,
                quot_init: func(rt, c"lean_environment_quot_init")?,
                mark_quot: func(rt, c"lean_environment_mark_quot_init")?,
                to_kernel: func(rt, c"lean_elab_environment_to_kernel_env")?,
                update_base: func(rt, c"lean_elab_environment_update_base_after_kernel_add")?,
                get_diag: func(rt, c"lean_kernel_get_diag")?,
                diag_enabled: func(rt, c"lean_kernel_diag_is_enabled")?,
                record_unfold: func(rt, c"lean_kernel_record_unfold")?,
                set_diag: func(rt, c"lean_kernel_set_diag")?,
                cache: RefCell::new(None),
                pool: None,
                stats: Cell::new(MirrorStats::default()),
                last: RefCell::new(None),
            })
        }
    }

    /// `Lean.Kernel.Environment.addDeclCore`. The call consumes `env` and borrows `decl` and `cancel`, as `lean_add_decl` does. The result is a new `Except Kernel.Exception Kernel.Environment` object.
    ///
    /// The call uses the mirror of the kernel (spec 09.6.3). It converts only the constants that the mirror does not have. If a constant of the mirror is not the constant of `env`, the call makes a new mirror.
    ///
    /// # Safety
    ///
    /// `env` is a `Kernel.Environment` object and `decl` is a `Declaration` object of the runtime.
    pub unsafe fn add_decl(
        &self,
        env: u64,
        max_heartbeat: usize,
        max_rec_depth: usize,
        decl: u64,
        cancel: u64,
    ) -> u64 {
        T_DECLS.fetch_add(1, Ordering::Relaxed);
        let mut m = self.take().unwrap_or_else(Mirror::new);
        if m.chk.memory() > MAX_MIRROR_BYTES {
            // SAFETY: the mirror owns its references.
            unsafe { self.release(m) };
            m = Mirror::new();
        }
        // SAFETY: the caller gives `env` and `decl`.
        let d = match unsafe { self.convert_and_mirror(env, &mut m, decl) } {
            Ok(d) => d,
            Err(x) => {
                // SAFETY: the caller gives `env`.
                let r = unsafe { self.error(env, &m.chk.st, x) };
                self.put(m);
                return r;
            }
        };
        // SAFETY: the caller gives `env`.
        let diag = unsafe { self.diag_of(env) };
        let mut d = d;
        // The heartbeat limit of the call, with `u64::MAX` for no limit, and the limit of the next pass.
        let cap = if max_heartbeat == 0 {
            u64::MAX
        } else {
            max_heartbeat as u64
        };
        let mut rebuilt = false;
        let mut passes = 0;
        let (m, before, fault) = loop {
            // `convert_and_mirror` can make a new mirror with the default limit, so the call sets the limit after it. The check has one pass with the limit of the call, because each lookup sees the Lean environment of the call (spec perf/06.2).
            m.chk.max_heartbeat = if cap == u64::MAX { 0 } else { cap };
            m.chk.max_rec_depth = max_rec_depth as u64;
            m.chk.diag_on = diag.is_some();
            // The diagnostics count the unfolds of engine R, so a call with diagnostics uses engine R only (spec perf/06.3).
            m.chk.engine = if diag.is_some() { Engine::R } else { engine() };
            m.chk.clear_diag();
            // The record clears the flag of `missed`, and the check does not record its lookups.
            let held = m.chk.st.name_count();
            m.chk.env.record_start(held);
            m.chk.env.record_stop();
            let before = m.chk.env.len();
            let Mirror {
                mut chk,
                origin,
                fixed,
                cache,
            } = m;
            let mut ls = LoadState {
                env,
                before,
                origin,
                fixed,
                cache,
                fault: None,
            };
            chk.env.source_on(true);
            let t = Instant::now();
            // SAFETY: the caller gives `cancel`, and the call borrows it.
            let (mut chk, dd, fault) = match unsafe { token(cancel) } {
                None => {
                    chk.src.kernel = self as *const Kernel<'_> as usize;
                    chk.src.state = &mut ls as *mut LoadState as usize;
                    let f = chk.add_decl(&d);
                    chk.src.kernel = 0;
                    chk.src.state = 0;
                    (chk, d, f)
                }
                // SAFETY: the caller gives `env` and `cancel`.
                Some(tk) => match unsafe { check_with_token(self, &mut ls, chk, d, tk) } {
                    Ok(r) => r,
                    Err(x) => {
                        // The checker of the mirror is on the thread of the check, so the call drops the mirror.
                        // SAFETY: the mirror owns the references of `ls.origin`, and the call owns `diag`.
                        unsafe {
                            self.release_origin(&mut ls.origin);
                            self.drop_diag(diag);
                        }
                        // SAFETY: the caller gives `env`. The exception has no `Store` objects, so an empty `Store` is sufficient.
                        return unsafe { self.error(env, &Store::new(), x) };
                    }
                },
            };
            let check_ns = add_time(&T_CHECK, t);
            chk.env.source_on(false);
            d = dd;
            let LoadState {
                origin,
                fixed,
                cache,
                fault: miss,
                ..
            } = ls;
            m = Mirror {
                chk,
                origin,
                fixed,
                cache,
            };
            passes += 1;
            let miss = match miss {
                None if matches!(&fault, Some(f) if f.kind == ErrorKind::Missed) => Some(
                    Miss::Fault("rulean: a lookup of the check found no constant".to_string()),
                ),
                x => x,
            };
            let miss = match miss {
                None => break (m, before, fault),
                Some(Miss::Stale) if rebuilt || passes >= MAX_PASSES => {
                    Miss::Fault("rulean: the new mirror is stale".to_string())
                }
                Some(x) => x,
            };
            if let Miss::Fault(msg) = miss {
                // SAFETY: the call owns `diag`, and the caller gives `env`.
                let r = unsafe {
                    self.drop_diag(diag);
                    self.error(env, &m.chk.st, Exc::Other(msg))
                };
                // SAFETY: the mirror owns its references.
                unsafe { self.release(m) };
                return r;
            }
            // A constant that the checker knows by name, or a constant without an origin, is not the constant of the Lean environment. The call makes a new mirror and checks again.
            rebuilt = true;
            T_RECHECKS.fetch_add(1, Ordering::Relaxed);
            T_RECHECK.fetch_add(check_ns, Ordering::Relaxed);
            self.stats.set(MirrorStats {
                rechecks: self.stats.get().rechecks + 1,
                ..self.stats.get()
            });
            T_REBUILDS.fetch_add(1, Ordering::Relaxed);
            self.stats.set(MirrorStats {
                rebuilds: self.stats.get().rebuilds + 1,
                ..self.stats.get()
            });
            let old = std::mem::replace(&mut m, Mirror::new());
            // SAFETY: the mirror owns its references.
            unsafe { self.release(old) };
            // SAFETY: the caller gives `env` and `decl`.
            let conv = unsafe { self.convert_and_mirror(env, &mut m, decl) };
            d = match conv {
                Ok(d) => d,
                Err(x) => {
                    // SAFETY: the call owns `diag`, and the caller gives `env`.
                    let r = unsafe {
                        self.drop_diag(diag);
                        self.error(env, &m.chk.st, x)
                    };
                    self.put(m);
                    return r;
                }
            };
        };
        if beats_log().is_some() {
            let name = decl_names(&d)
                .first()
                .map(|&n| name_string(&m.chk.st, n))
                .unwrap_or_default();
            *self.last.borrow_mut() = Some((m.chk.heartbeats(), name));
        }
        let Mirror {
            chk,
            origin,
            fixed,
            cache,
        } = m;
        let t = Instant::now();
        // SAFETY: the caller gives `env` and `decl`, and the call owns `diag`.
        let r = unsafe {
            self.finish(
                env,
                chk,
                origin,
                (fixed, cache),
                (d, fault),
                (before, decl, diag),
            )
        };
        add_time(&T_RESULT, t);
        r
    }

    /// The end of `add_decl` after the check: the exception, or the new environment with the new constants and the diagnostics. The call consumes `env` and `diag`, and puts the mirror back if it can be used again.
    ///
    /// # Safety
    ///
    /// `env` is a live `Kernel.Environment` object and `decl` is a live `Declaration` object. `diag` is an owned `Kernel.Diagnostics` object, if any.
    unsafe fn finish(
        &self,
        env: u64,
        mut chk: Checker,
        origin: BTreeMap<u32, Entry>,
        (fixed, cache): (HashSet<u32>, conv::Cache),
        (d, fault): (Decl, Option<Fault>),
        (before, decl, diag): (usize, u64, Option<u64>),
    ) -> u64 {
        if let Some(f) = fault {
            let exc = exception(&mut chk, &d, f, decl);
            // SAFETY: the caller gives `env`, and the call owns `diag`.
            let r = unsafe {
                self.drop_diag(diag);
                self.error(env, &chk.st, exc)
            };
            // A failed check adds no constant to the Lean environment, so the mirror must not keep one.
            chk.env.truncate(before);
            self.put(Mirror {
                chk,
                origin,
                fixed,
                cache,
            });
            return r;
        }
        // SAFETY: the caller gives `env` and `decl`.
        let r = unsafe { self.add_new(env, &chk, &d, before, decl) };
        let m = Mirror {
            chk,
            origin,
            fixed,
            cache,
        };
        match r {
            Ok(e) => {
                let mut m = m;
                // SAFETY: `e` is the new environment, and the call owns it. The mirror then has the origin of each new constant.
                let ok = unsafe { self.record_new(e, &mut m, before) };
                let e = match diag {
                    // SAFETY: the call owns `e` and `diag`.
                    Some(g) => unsafe { self.with_diag(e, &m.chk, g) },
                    None => e,
                };
                if ok {
                    self.put(m);
                } else {
                    // SAFETY: the mirror owns its references.
                    unsafe { self.release(m) };
                }
                // SAFETY: the maker makes `Except.ok e`, and the result owns `e`.
                unsafe { LeanMake::new(self.rt) }.ctor(1, &[e], &[])
            }
            Err(r) => {
                // The Lean environment does not have the new constants, so the call drops the mirror.
                // SAFETY: the mirror owns its references, and the call owns `diag`.
                unsafe {
                    self.release(m);
                    self.drop_diag(diag);
                }
                r
            }
        }
    }

    /// The kernel diagnostics of `env`, if they are enabled (`scoped_diagnostics`). The result is an owned `Kernel.Diagnostics` object.
    ///
    /// # Safety
    ///
    /// `env` is a live `Kernel.Environment` object. The call does not consume it.
    unsafe fn diag_of(&self, env: u64) -> Option<u64> {
        // SAFETY: the exported functions consume their arguments, so the call gives them new references.
        unsafe {
            self.rt.inc(env);
            let d = (self.get_diag)(env);
            self.rt.inc(d);
            if (self.diag_enabled)(d) != 0 {
                Some(d)
            } else {
                self.rt.dec(d);
                None
            }
        }
    }

    /// Records the unfolds of the checker in the diagnostics `diag` and puts them into the environment `e` (`scoped_diagnostics::update`). The call consumes `e` and `diag`, and gives the new environment.
    ///
    /// # Safety
    ///
    /// `e` is a live `Kernel.Environment` object and `diag` is a live `Kernel.Diagnostics` object. The call owns both.
    unsafe fn with_diag(&self, e: u64, chk: &Checker, diag: u64) -> u64 {
        let mut d = diag;
        for &(n, k) in &chk.diag {
            let name = {
                // SAFETY: the encoder gives the maker only objects that it made.
                let mut m = unsafe { LeanMake::new(self.rt) };
                Encoder::new(&mut m, &chk.st).name(n)
            };
            // SAFETY: `recordUnfold` consumes the diagnostics and the name, and gives new diagnostics. The call owns `name` and gives back its reference at the end.
            unsafe {
                for _ in 0..k {
                    self.rt.inc(name);
                    d = (self.record_unfold)(d, name);
                }
                self.rt.dec(name);
            }
        }
        // SAFETY: `setDiagnostics` consumes the environment and the diagnostics.
        unsafe { (self.set_diag)(e, d) }
    }

    /// Gives back the reference to the diagnostics `diag`, if there is one.
    ///
    /// # Safety
    ///
    /// The call owns `diag`.
    unsafe fn drop_diag(&self, diag: Option<u64>) {
        if let Some(d) = diag {
            // SAFETY: the contract of the function.
            unsafe { self.rt.dec(d) };
        }
    }

    /// Converts `decl` into the store of the mirror `m`, and mirrors the constants of `env` that its check can use. If a constant of the mirror is not the constant of `env`, the call puts a new mirror into `m` and converts again.
    ///
    /// # Safety
    ///
    /// `env` is a live `Kernel.Environment` object and `decl` is a live `Declaration` object. The call does not consume them.
    unsafe fn convert_and_mirror(&self, env: u64, m: &mut Mirror, decl: u64) -> Result<Decl, Exc> {
        for _ in 0..2 {
            let t = Instant::now();
            let d = Converter::with_cache(&self.h, &mut m.chk.st, &mut m.cache).declaration(decl);
            add_time(&T_DECL, t);
            let d = d.map_err(|f| self.conversion_exception(decl, f))?;
            let names = walk_names(&mut m.chk, &d);
            let t = Instant::now();
            // SAFETY: the caller gives `env`.
            let mirrored = unsafe { self.mirror_from(env, m, names, &decl_terms(&d), true) };
            add_time(&T_MIRROR, t);
            match mirrored {
                Ok(()) => return Ok(d),
                Err(Miss::Fault(msg)) => return Err(Exc::Other(msg)),
                Err(Miss::Stale) => {
                    T_REBUILDS.fetch_add(1, Ordering::Relaxed);
                    self.stats.set(MirrorStats {
                        rebuilds: self.stats.get().rebuilds + 1,
                        ..self.stats.get()
                    });
                    let old = std::mem::replace(m, Mirror::new());
                    // SAFETY: the mirror owns its references.
                    unsafe { self.release(old) };
                }
            }
        }
        // A new mirror has no constant, so its mirror cannot be stale.
        Err(Exc::Other("rulean: the new mirror is stale".to_string()))
    }

    /// The exception for the fault `f` of the conversion of the `Declaration` object `decl`. The conversion stops at a metavariable or a free variable, and the C++ kernel gives `declHasMVars` or `declHasFVars` with the first part of the declaration that has one (`conv::decl_vars`). The other faults give `other` with the reason.
    ///
    /// The C++ kernel checks a part only after the checks of the parts before it, for example the type of a definition before its value. rulean gives the exception before these checks, so a declaration with two errors can get another exception than in the C++ kernel.
    fn conversion_exception(&self, decl: u64, f: ConvFault) -> Exc {
        if matches!(f.kind, FaultKind::MetaVar | FaultKind::FreeVar)
            && let Ok(Some((kind, name, e))) = conv::decl_vars(&self.h, decl)
        {
            let tag = if kind == FaultKind::MetaVar {
                DECL_HAS_MVARS
            } else {
                DECL_HAS_FVARS
            };
            return Exc::DeclVars(tag, name, e);
        }
        Exc::Other(f.to_string())
    }

    /// Adds the new constants of the checker, the slots after `before`, to `env`. The result is the new environment, or the `Except.error` object of the call.
    ///
    /// # Safety
    ///
    /// `env` is a live `Kernel.Environment` object, and the call consumes it. `decl` is a live `Declaration` object.
    unsafe fn add_new(
        &self,
        env: u64,
        chk: &Checker,
        d: &Decl,
        before: usize,
        decl: u64,
    ) -> Result<u64, u64> {
        let mut e = env;
        // SAFETY: the caller gives `decl`.
        if let Some(infos) = unsafe { self.shared_infos(decl) } {
            for n in declared_names(chk, d) {
                // SAFETY: `e` is a live environment.
                if let Some(ci) = unsafe { self.lookup(e, &chk.st, n) } {
                    // SAFETY: the call owns `ci` and each object of `infos`.
                    unsafe {
                        self.rt.dec(ci);
                        for i in infos {
                            self.rt.dec(i);
                        }
                        return Err(self.error(e, &chk.st, Exc::Already(n)));
                    }
                }
            }
            for ci in infos {
                // SAFETY: `add` consumes the environment and the constant, and gives a new environment.
                e = unsafe { (self.add)(e, ci) };
            }
            return Ok(e);
        }
        for s in before + 1..=chk.env.len() {
            let k = chk.env.at(s as u32).clone();
            // SAFETY: `e` is a live environment.
            if let Some(ci) = unsafe { self.lookup(e, &chk.st, k.name) } {
                // SAFETY: the test owns `ci`. A name that the mirror does not have, such as a name that the check of a nested inductive makes, can be in the Lean environment.
                unsafe {
                    self.rt.dec(ci);
                    return Err(self.error(e, &chk.st, Exc::Already(k.name)));
                }
            }
            let all = all_of(d, k.name);
            let ci = {
                // SAFETY: the encoder gives the maker only objects that it made.
                let mut m = unsafe { LeanMake::new(self.rt) };
                Encoder::new(&mut m, &chk.st).constant(&k, &all)
            };
            match ci {
                // SAFETY: `add` consumes the environment and the constant, and gives a new environment.
                Ok(ci) => e = unsafe { (self.add)(e, ci) },
                // SAFETY: `e` is a live environment.
                Err(f) => return Err(unsafe { self.error(e, &chk.st, Exc::Other(f.to_string())) }),
            }
        }
        if matches!(d, Decl::Quot(_)) {
            // SAFETY: `e` is a live environment. `quot_init` consumes it, so the call gives it a new reference.
            let init = unsafe {
                self.rt.inc(e);
                (self.quot_init)(e)
            };
            if init == 0 {
                // SAFETY: `mark_quot` consumes `e` and gives a new environment.
                e = unsafe { (self.mark_quot)(e) };
            }
        }
        Ok(e)
    }

    /// Records the origin of each new constant of the mirror, the slots after `before`: the `ConstantInfo` object of `e` and the constants that it refers to. The result is false if `e` does not have a new constant, and the mirror is then not correct.
    ///
    /// # Safety
    ///
    /// `e` is a live `Kernel.Environment` object. The call does not consume it.
    unsafe fn record_new(&self, e: u64, m: &mut Mirror, before: usize) -> bool {
        for s in before + 1..=m.chk.env.len() {
            let k = m.chk.env.at(s as u32);
            // SAFETY: the caller gives `e`.
            let Some(ci) = (unsafe { self.lookup(e, &m.chk.st, k.name) }) else {
                return false;
            };
            let refs = direct_refs(&m.chk.st, k);
            // SAFETY: `lookup` gives a live object of this thread.
            unsafe { self.share(ci) };
            if let Some(old) = m.origin.insert(k.name.0, Entry { ci, refs }) {
                // SAFETY: the mirror owned the reference of the old entry.
                unsafe { self.rt.dec(old.ci) };
            }
        }
        true
    }

    /// Drops the mirror `m` and its references to the `ConstantInfo` objects.
    ///
    /// # Safety
    ///
    /// The mirror owns one reference to the object of each entry.
    unsafe fn release(&self, m: Mirror) {
        let mut origin = m.origin;
        // SAFETY: the contract of the function.
        unsafe { self.release_origin(&mut origin) };
    }

    /// Gives back the references of the entries of `origin` and removes the entries.
    ///
    /// # Safety
    ///
    /// The map owns one reference to the object of each entry.
    unsafe fn release_origin(&self, origin: &mut BTreeMap<u32, Entry>) {
        for (_, e) in std::mem::take(origin) {
            // SAFETY: the contract of the function.
            unsafe { self.rt.dec(e.ci) };
        }
    }

    /// Uses the mirrors of `pool` for `add_decl`, and not a mirror of this kernel only. All the kernels of the pool must use the same Lean runtime.
    pub fn share_mirrors(&mut self, pool: &'a MirrorPool) {
        self.pool = Some(pool);
    }

    /// Takes a mirror from the pool, or the mirror of this kernel.
    fn take(&self) -> Option<Mirror> {
        match self.pool {
            Some(p) => p.mirrors.lock().unwrap_or_else(|e| e.into_inner()).pop(),
            None => self.cache.borrow_mut().take(),
        }
    }

    /// Marks `ci` as shared between threads if the kernel has a pool, because a mirror of the pool can give back its reference on another thread.
    ///
    /// # Safety
    ///
    /// `ci` is a live object of this thread.
    unsafe fn share(&self, ci: u64) {
        if self.pool.is_some() {
            // SAFETY: the contract of the function.
            unsafe { self.rt.mark_mt(ci) };
        }
    }

    /// Keeps the mirror `m` for the next call. The constants that the source added during the check go to the main list of the environment, and the hidden constants are removed (`Env::settle`).
    fn put(&self, m: Mirror) {
        let mut m = m;
        m.chk.env.settle();
        if let Some(p) = self.pool {
            p.mirrors.lock().unwrap_or_else(|e| e.into_inner()).push(m);
            return;
        }
        if let Some(old) = self.cache.replace(Some(m)) {
            // A call takes the mirror first, so no other mirror is there.
            // SAFETY: the mirror owns its references.
            unsafe { self.release(old) };
        }
    }

    /// The counts of the mirror of this kernel since it was made.
    pub fn mirror_stats(&self) -> MirrorStats {
        self.stats.get()
    }

    /// `Lean.Kernel.Environment.addDeclWithoutChecking`. The call consumes `env` and borrows `decl`, as `lean_add_decl_without_checking` does. The result is a new `Except Kernel.Exception Kernel.Environment` object.
    ///
    /// The call does what the C++ kernel does when `check` is false. An axiom, a definition, a theorem and an opaque constant get no check. A mutual block must not be empty and must be unsafe or partial, and its members get no other check. An inductive block and the quotient get the full check of `add_decl`, because the C++ kernel always checks them.
    ///
    /// # Safety
    ///
    /// `env` is a `Kernel.Environment` object and `decl` is a `Declaration` object of the runtime.
    pub unsafe fn add_decl_without_checking(&self, env: u64, decl: u64) -> u64 {
        let mut st = Store::new();
        let d = match conv::declaration(&self.h, &mut st, decl) {
            Ok(d) => d,
            // SAFETY: the caller gives `env`.
            Err(f) => return unsafe { self.error(env, &st, Exc::Other(f.to_string())) },
        };
        let bad_mutual = match &d {
            Decl::Quot(_) | Decl::Induct(_) => {
                // SAFETY: the caller gives `env` and `decl`.
                return unsafe { self.add_decl(env, 0, 0, decl, boxed(0)) };
            }
            Decl::Mutual(ds) if ds.is_empty() => Some("invalid empty mutual definition"),
            Decl::Mutual(ds) if ds[0].safety == Safety::Safe => {
                Some("invalid mutual definition, declaration is not tagged as unsafe/partial")
            }
            _ => None,
        };
        if let Some(msg) = bad_mutual {
            // SAFETY: the caller gives `env`.
            return unsafe { self.error(env, &st, Exc::Other(msg.to_string())) };
        }
        // SAFETY: the caller gives `decl`, and the conversion found a kind without recursors.
        let infos = unsafe { self.shared_infos(decl) }.expect("a declaration without recursors");
        let mut e = env;
        for ci in infos {
            // SAFETY: `add` consumes the environment and the constant, and gives a new environment.
            e = unsafe { (self.add)(e, ci) };
        }
        // SAFETY: the maker makes `Except.ok e`, and the result owns `e`.
        unsafe { LeanMake::new(self.rt) }.ctor(1, &[e], &[])
    }

    /// `Lean.Environment.addDeclCore` with `doCheck`, which is `lean_elab_add_decl` of Lean v4.36.0. The call consumes `env` and borrows `decl` and `cancel`. The result is a new `Except Kernel.Exception Lean.Environment` object.
    ///
    /// The C++ function makes the kernel environment of `env`, adds the declaration to it with the C++ kernel, and gives the new kernel environment to `updateBaseAfterKernelAdd`. This call does the same with `add_decl`. The exception of a rejected declaration has the kernel environment, as the C++ exception has.
    ///
    /// # Safety
    ///
    /// `env` is a `Lean.Environment` object and `decl` is a `Declaration` object of the runtime.
    pub unsafe fn elab_add_decl(
        &self,
        env: u64,
        max_heartbeat: usize,
        max_rec_depth: usize,
        decl: u64,
        cancel: u64,
    ) -> u64 {
        // SAFETY: the caller gives `env`, `decl` and `cancel`, and `add_decl` consumes the kernel environment.
        unsafe {
            self.elab(env, |k| {
                self.add_decl(k, max_heartbeat, max_rec_depth, decl, cancel)
            })
        }
    }

    /// `Lean.Environment.addDeclCore` without `doCheck`, which is `lean_elab_add_decl_without_checking` of Lean v4.36.0. The call consumes `env` and borrows `decl`. The result is a new `Except Kernel.Exception Lean.Environment` object.
    ///
    /// # Safety
    ///
    /// `env` is a `Lean.Environment` object and `decl` is a `Declaration` object of the runtime.
    pub unsafe fn elab_add_decl_without_checking(&self, env: u64, decl: u64) -> u64 {
        // SAFETY: the caller gives `env` and `decl`, and `add_decl_without_checking` consumes the kernel environment.
        unsafe { self.elab(env, |k| self.add_decl_without_checking(k, decl)) }
    }

    /// Runs `add` on the kernel environment of the `Lean.Environment` object `env`, and gives the result for `env`. `add` consumes the kernel environment and gives an `Except Kernel.Exception Kernel.Environment` object. The call consumes `env`.
    ///
    /// # Safety
    ///
    /// `env` is a live `Lean.Environment` object, and `add` has the contract above.
    unsafe fn elab(&self, env: u64, add: impl FnOnce(u64) -> u64) -> u64 {
        // SAFETY: `toKernelEnv` consumes its argument, so the call gives it a new reference to `env`.
        let kenv = unsafe {
            self.rt.inc(env);
            (self.to_kernel)(env)
        };
        let r = add(kenv);
        // `Except.error` has the tag 0 and `Except.ok` has the tag 1. The two `Except` types have the same exception.
        if self.word(r) >> 56 != 1 {
            // SAFETY: the call owns `env`, and the exception does not keep it.
            unsafe { self.rt.dec(env) };
            return r;
        }
        // SAFETY: `r` is `Except.ok` with the new kernel environment, and `updateBaseAfterKernelAdd` consumes its arguments.
        let e = unsafe {
            let k = self.field(r, 0);
            self.rt.inc(k);
            self.rt.dec(r);
            (self.update_base)(env, k)
        };
        // SAFETY: the maker makes `Except.ok e`, and the result owns `e`.
        unsafe { LeanMake::new(self.rt) }.ctor(1, &[e], &[])
    }

    /// The Lean runtime of the kernel.
    pub fn runtime(&self) -> &'a Runtime {
        self.rt
    }

    /// The verdict of the `Except Kernel.Exception α` object `r`.
    pub fn verdict(&self, r: u64) -> Verdict {
        // `Except.error` has the tag 0 and `Except.ok` has the tag 1.
        if self.word(r) >> 56 == 1 {
            return Verdict::Ok;
        }
        let x = self.field(r, 0);
        // A constructor of `Kernel.Exception` without fields is a boxed scalar.
        Verdict::Err(if x & 1 == 1 {
            x >> 1
        } else {
            self.word(x) >> 56
        })
    }

    /// Compares two results of an `addDecl` function for the `Declaration` object `decl`, for the dual-kernel build (spec 11.3). `cpp` is the result of the C++ kernel and `ours` is the result of rulean. `elab` is true if the results have a `Lean.Environment`, and false if they have a `Kernel.Environment`. The call borrows its arguments. The result is `None` if the two results agree, or else the difference.
    ///
    /// The verdicts must be the same, and two exceptions must have the same constructor. `deterministicTimeout` and `interrupted` of the C++ kernel agree with each result of rulean, because rulean can count fewer heartbeats (deviation D2) and reads the cancel token at other times. `interrupted` of rulean agrees with each result of the C++ kernel for the same reason. For an inductive block, the types, the constructors and the recursors must be the same constants in the two environments. For the other kinds, the two kernels add the objects of the declaration, so the verdicts are sufficient.
    ///
    /// # Safety
    ///
    /// `decl` is a live `Declaration` object, and `cpp` and `ours` are live `Except` objects of this kind.
    pub unsafe fn compare_add(&self, decl: u64, cpp: u64, ours: u64, elab: bool) -> Option<String> {
        let (a, b) = (self.verdict(cpp), self.verdict(ours));
        if matches!(a, Verdict::Err(DETERMINISTIC_TIMEOUT | INTERRUPTED))
            || b == Verdict::Err(INTERRUPTED)
        {
            return None;
        }
        let mut st = Store::new();
        let d = conv::declaration(&self.h, &mut st, decl).ok();
        let what = match &d {
            Some(Decl::Quot(_)) => "the quotient".to_string(),
            Some(d) => {
                let names: Vec<String> = decl_names(d)
                    .iter()
                    .map(|&n| String::from_utf8_lossy(&st.name_text(n)).into_owned())
                    .collect();
                names.join(", ")
            }
            None => "a declaration that rulean cannot convert".to_string(),
        };
        if a != b {
            return Some(format!(
                "{what}: the C++ kernel gives {a:?} and rulean gives {b:?}"
            ));
        }
        let (Verdict::Ok, Some(Decl::Induct(blk))) = (a, &d) else {
            return None;
        };
        // SAFETY: the results are `Except.ok` with an environment, and the call owns the new references.
        let envs = unsafe {
            [cpp, ours].map(|r| {
                let e = self.field(r, 0);
                self.rt.inc(e);
                if elab { (self.to_kernel)(e) } else { e }
            })
        };
        let mut names: Vec<NameId> = decl_names(&Decl::Induct(blk.clone()));
        for t in &blk.types {
            names.push(st.name_str_bytes(t.name, b"rec"));
        }
        // A nested inductive type has the recursors `rec_1`, `rec_2` and so on of the auxiliary types, after the name of the first type.
        if let Some(first) = blk.types.first() {
            for i in 1.. {
                let n = st.name_str_bytes(first.name, format!("rec_{i}").as_bytes());
                // SAFETY: `envs[0]` is a live environment.
                match unsafe { self.lookup(envs[0], &st, n) } {
                    Some(ci) => {
                        // SAFETY: the call owns `ci`.
                        unsafe { self.rt.dec(ci) };
                        names.push(n);
                    }
                    None => break,
                }
            }
        }
        let mut diff = None;
        for n in names {
            // SAFETY: the environments are live, and the call owns each `ConstantInfo` object that `lookup` gives.
            let [x, y] = envs.map(|e| unsafe {
                self.lookup(e, &st, n).map(|ci| {
                    let k = Converter::new(&self.h, &mut st)
                        .constant(ci)
                        .map_err(|f| f.to_string());
                    self.rt.dec(ci);
                    k
                })
            });
            if x != y {
                let name = String::from_utf8_lossy(&st.name_text(n)).into_owned();
                diff = Some(format!(
                    "{what}: the constant {name} is not the same in the two environments"
                ));
                break;
            }
        }
        // SAFETY: the call owns the environments.
        unsafe {
            for e in envs {
                self.rt.dec(e);
            }
        }
        diff
    }

    /// Compares two results of a term function, for the dual-kernel build (spec 11.3). `cpp` is the result of the C++ kernel and `ours` is the result of rulean. `bool` is true for `isDefEq`, which gives a `Bool`. The call borrows its arguments. The result is `None` if the two results agree, or else the difference.
    ///
    /// The verdicts must be the same, two exceptions must have the same constructor, and the results of `isDefEq` must be the same. The terms of `whnf` and `check` are not compared, because the results of rulean have no `mdata` (spec 09.6.2). `deterministicTimeout` and `interrupted` of the C++ kernel agree with each result of rulean, because the C++ functions use the heartbeat limit of the thread and rulean has no limit for these functions.
    pub fn compare_term(&self, cpp: u64, ours: u64, bool: bool) -> Option<String> {
        let (a, b) = (self.verdict(cpp), self.verdict(ours));
        if matches!(a, Verdict::Err(DETERMINISTIC_TIMEOUT | INTERRUPTED)) {
            return None;
        }
        if a != b {
            return Some(format!("the C++ kernel gives {a:?} and rulean gives {b:?}"));
        }
        if bool && a == Verdict::Ok && self.field(cpp, 0) != self.field(ours, 0) {
            let [x, y] = [cpp, ours].map(|r| self.field(r, 0) == boxed(1));
            return Some(format!("the C++ kernel gives {x} and rulean gives {y}"));
        }
        None
    }

    /// Runs an `addDecl` function of the C++ kernel (`cpp`) and of rulean (`ours`) on `env`, for the dual-kernel build (spec 11.3). The two functions consume the environment, and the call consumes `env`. `cpp` takes the environment and the heartbeat limit, and `max` is the limit of the call, or `None` for a function without a limit. If the results differ (`compare_add`), the call writes the difference to the standard error and stops the process. Otherwise the result is the result of rulean.
    ///
    /// If the file of `RULEAN_DUAL_BEATS` is open, `max` is not `None` and the two kernels accept the declaration, the call also finds the heartbeats of the C++ kernel for the declaration (`cpp_beats`) and writes a line to the file (spec 09.6.4).
    ///
    /// # Safety
    ///
    /// `env` is a live environment and `decl` is a live `Declaration` object. `cpp` and `ours` give `Except` objects of the kind that `elab` tells.
    pub unsafe fn dual_add(
        &self,
        env: u64,
        decl: u64,
        (elab, what): (bool, &str),
        (cpp, max): (impl Fn(u64, usize) -> u64, Option<usize>),
        ours: impl FnOnce(u64) -> u64,
    ) -> u64 {
        let log = beats_log().zip(max);
        let t = Instant::now();
        // SAFETY: each function consumes a reference to `env`.
        let a = unsafe {
            self.rt.inc(env);
            cpp(env, max.unwrap_or(0))
        };
        add_time(&T_CPP, t);
        if log.is_some() {
            // SAFETY: the calibration below uses this reference.
            unsafe { self.rt.inc(env) };
            self.last.borrow_mut().take();
        }
        let b = ours(env);
        // SAFETY: the caller gives `decl`, and the results are live.
        if let Some(r) = unsafe { self.compare_add(decl, a, b, elab) } {
            eprintln!("rulean dual: {what}: {r}");
            std::process::abort();
        }
        let both = self.verdict(a) == Verdict::Ok && self.verdict(b) == Verdict::Ok;
        // SAFETY: the call owns `a`, and only the result of rulean goes back.
        unsafe { self.rt.dec(a) };
        if let Some((file, max)) = log {
            let last = self.last.borrow_mut().take();
            if both && let Some((ours, name)) = last {
                // SAFETY: the call owns the reference of `env` from above.
                let theirs = unsafe { self.cpp_beats(env, &cpp, ours, max) };
                if let Some(theirs) = theirs {
                    use std::io::Write;
                    // The line goes to the file in one write. The file is open for append, so the lines of the processes of a parallel build do not mix.
                    let line = format!("{ours} {theirs} {name}\n");
                    let mut f = file.lock().unwrap_or_else(|e| e.into_inner());
                    // An error is ignored, because the line is only a measurement.
                    let _ = f.write_all(line.as_bytes());
                }
            }
            // SAFETY: the call owns the reference of `env` from above.
            unsafe { self.rt.dec(env) };
        }
        b
    }

    /// The heartbeats of the C++ kernel for a declaration that it accepts, for the calibration of the dual-kernel build (spec 09.6.4). `ours` is the count of rulean and `max` is the limit of the call, with 0 for no limit. The C++ kernel does not give its count, so the call finds the smallest limit with which `cpp` accepts. Before each check, it sets the counter of the thread to 0 with `lean::reset_heartbeat`, as the task manager does at the start of a task. A limit of 0 is no limit, so a count of 0 gives 1. The result is `None` if Lean has no `lean::reset_heartbeat`.
    ///
    /// The search starts at `ours - 1`, because the count of rulean must not be above the count of the C++ kernel (deviation D2). The counter of the thread then has the count of the last check, and not the count of the task.
    ///
    /// # Safety
    ///
    /// `env` is a live environment, and `cpp` consumes a reference to it.
    pub unsafe fn cpp_beats(
        &self,
        env: u64,
        cpp: &impl Fn(u64, usize) -> u64,
        ours: u64,
        max: usize,
    ) -> Option<u64> {
        // SAFETY: `lean::reset_heartbeat` of Lean v4.36.0 has no arguments and no result.
        let reset =
            unsafe { func::<unsafe extern "C" fn()>(self.rt, c"_ZN4lean15reset_heartbeatEv") }
                .ok()?;
        let accepts = |limit: u64| {
            let limit = usize::try_from(limit).unwrap_or(usize::MAX);
            // SAFETY: the contract of the function. The check gets a new reference to `env`.
            unsafe {
                reset();
                self.rt.inc(env);
                let r = cpp(env, limit);
                let ok = self.verdict(r) == Verdict::Ok;
                self.rt.dec(r);
                ok
            }
        };
        // The C++ kernel accepted with `max` and a counter that can be above 0, so its count is at most `max`.
        let top = if max == 0 { u64::MAX } else { max as u64 };
        let (mut lo, mut hi) = if ours > 1 && accepts(ours - 1) {
            (1, ours - 1)
        } else {
            (ours.max(1), ours.max(1))
        };
        // `lo` is at most the count. If `hi` does not accept, the count is above `hi`.
        while hi < top && !accepts(hi) {
            lo = hi + 1;
            hi = hi.saturating_mul(2).min(top);
        }
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if accepts(mid) {
                hi = mid;
            } else {
                lo = mid + 1;
            }
        }
        Some(hi)
    }

    /// Runs a term function of the C++ kernel (`cpp`) and of rulean (`ours`) on the objects `args`, for the dual-kernel build (spec 11.3). The two functions consume the objects, and the call consumes them. If the results differ (`compare_term`), the call writes the difference to the standard error and stops the process. Otherwise the result is the result of rulean.
    ///
    /// # Safety
    ///
    /// `args` are live objects, and `cpp` and `ours` give `Except` objects. `bool` is true if they give `Except Kernel.Exception Bool`.
    pub unsafe fn dual_term(
        &self,
        args: &[u64],
        bool: bool,
        what: &str,
        cpp: impl FnOnce() -> u64,
        ours: impl FnOnce() -> u64,
    ) -> u64 {
        // SAFETY: each function consumes a reference to each object.
        let a = unsafe {
            for &o in args {
                self.rt.inc(o);
            }
            cpp()
        };
        let b = ours();
        if let Some(r) = self.compare_term(a, b, bool) {
            eprintln!("rulean dual: {what}: {r}");
            std::process::abort();
        }
        // SAFETY: the call owns `a`, and only the result of rulean goes back.
        unsafe { self.rt.dec(a) };
        b
    }

    /// `Lean.Kernel.isDefEq`. The call consumes `env`, `lctx`, `a` and `b`, as `lean_kernel_is_def_eq` does. The result is a new `Except Kernel.Exception Bool` object.
    ///
    /// # Safety
    ///
    /// `env` is a `Lean.Environment` object, `lctx` is a `LocalContext` object, and `a` and `b` are `Expr` objects of the runtime.
    pub unsafe fn is_def_eq(&self, env: u64, lctx: u64, a: u64, b: u64) -> u64 {
        // SAFETY: the contract of the function.
        unsafe { self.term(env, lctx, &[a, b], TermOp::IsDefEq) }
    }

    /// `Lean.Kernel.whnf`. The call consumes `env`, `lctx` and `e`, as `lean_kernel_whnf` does. The result is a new `Except Kernel.Exception Expr` object.
    ///
    /// # Safety
    ///
    /// `env` is a `Lean.Environment` object, `lctx` is a `LocalContext` object, and `e` is an `Expr` object of the runtime.
    pub unsafe fn whnf(&self, env: u64, lctx: u64, e: u64) -> u64 {
        // SAFETY: the contract of the function.
        unsafe { self.term(env, lctx, &[e], TermOp::Whnf) }
    }

    /// `Lean.Kernel.check`. The call consumes `env`, `lctx` and `e`, as `lean_kernel_check` does. The result is a new `Except Kernel.Exception Expr` object with the type of `e`.
    ///
    /// The check does not look at the universe level parameters of `e`, as `type_checker::check` without parameters does.
    ///
    /// # Safety
    ///
    /// `env` is a `Lean.Environment` object, `lctx` is a `LocalContext` object, and `e` is an `Expr` object of the runtime.
    pub unsafe fn check(&self, env: u64, lctx: u64, e: u64) -> u64 {
        // SAFETY: the contract of the function.
        unsafe { self.term(env, lctx, &[e], TermOp::Check) }
    }

    /// The common part of the term functions. The C++ kernel makes `type_checker(env.to_kernel_env(), local_ctx(lctx))`, which is safe and has no level parameters, and the call does the same.
    ///
    /// # Safety
    ///
    /// The contract of the term functions. The call consumes `env`, `lctx` and each object of `terms`.
    unsafe fn term(&self, env: u64, lctx: u64, terms: &[u64], op: TermOp) -> u64 {
        // SAFETY: `toKernelEnv` consumes the `Lean.Environment` and gives a new `Kernel.Environment`.
        let kenv = unsafe { (self.to_kernel)(env) };
        // SAFETY: `kenv` is a live environment, and the caller gives `lctx` and `terms`.
        let r = unsafe { self.term_core(kenv, lctx, terms, op) };
        // SAFETY: the call owns `lctx` and `terms`, and the result does not keep them.
        unsafe {
            self.rt.dec(lctx);
            for &t in terms {
                self.rt.dec(t);
            }
        }
        r
    }

    /// The term function `op` on `terms` in the kernel environment `kenv`. The call consumes `kenv` and borrows `lctx` and `terms`.
    ///
    /// # Safety
    ///
    /// `kenv` is a live `Kernel.Environment` object, `lctx` is a `LocalContext` object, and `terms` are `Expr` objects.
    unsafe fn term_core(&self, kenv: u64, lctx: u64, terms: &[u64], op: TermOp) -> u64 {
        let mut m = Mirror::new();
        let conv = {
            let mut c = Converter::new(&self.h, &mut m.chk.st);
            c.local_context(lctx).and_then(|locals| {
                let ids = terms
                    .iter()
                    .map(|&t| c.expr(t))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok((locals, ids, c.level_mvars(), c.far()))
            })
        };
        let (locals, ids, lmvars, far) = match conv {
            Ok(x) => x,
            // SAFETY: the caller gives `kenv`.
            Err(f) => return unsafe { self.error(kenv, &m.chk.st, Exc::Other(f.to_string())) },
        };
        let mut start: Vec<ExprId> = Vec::new();
        for l in &locals {
            start.push(l.ty);
            start.extend(l.value);
        }
        start.extend_from_slice(&ids);
        // SAFETY: the caller gives `kenv`.
        let mirrored = unsafe { self.mirror_from(kenv, &mut m, Vec::new(), &start, false) };
        // The term functions do not keep the mirror.
        let Mirror {
            mut chk,
            mut origin,
            ..
        } = m;
        // SAFETY: the map owns its references.
        unsafe { self.release_origin(&mut origin) };
        if let Err(x) = mirrored {
            let msg = match x {
                Miss::Fault(msg) => msg,
                Miss::Stale => "rulean: a new mirror is stale".to_string(),
            };
            // SAFETY: the caller gives `kenv`.
            return unsafe { self.error(kenv, &chk.st, Exc::Other(msg)) };
        }
        chk.begin(Vec::new(), Safety::Safe);
        for l in &locals {
            let e = chk.mk_local(l.user_name, l.info, l.ty, l.value);
            if e != l.e {
                // The conversion and the checker must give the same free variable to a declaration, because the terms refer to the free variables of the conversion.
                let msg = "rulean: the local context of the checker is not the local context of the conversion";
                // SAFETY: the caller gives `kenv`.
                return unsafe { self.error(kenv, &chk.st, Exc::Other(msg.into())) };
            }
        }
        let out = match op {
            TermOp::IsDefEq => Out::Bool(chk.is_def_eq(ids[0], ids[1])),
            TermOp::Whnf => Out::Expr(chk.whnf(ids[0])),
            TermOp::Check => Out::Expr(chk.check_ignore_undefined_universes(ids[0])),
        };
        if let Some(f) = chk.fault() {
            let known: Vec<NameId> = locals.iter().map(|l| l.fvar).collect();
            let exc = term_exception(&mut chk, &start, f, &known, (lctx, &lmvars, &far));
            // SAFETY: the caller gives `kenv`.
            return unsafe { self.error(kenv, &chk.st, exc) };
        }
        let v = match out {
            Out::Bool(b) => Ok(boxed(u64::from(b))),
            Out::Expr(e) => {
                let fvars = locals.iter().map(|l| l.fvar).collect();
                // SAFETY: the encoder gives the maker only objects that it made.
                let mut m = unsafe { LeanMake::new(self.rt) };
                Encoder::new(&mut m, &chk.st)
                    .with_fvars(fvars)
                    .with_far(far)
                    .with_level_mvars(&lmvars)
                    .expr(e)
            }
        };
        match v {
            Ok(v) => {
                // SAFETY: the call owns `kenv`, and a result without an exception does not keep it.
                unsafe { self.rt.dec(kenv) };
                // SAFETY: the maker makes `Except.ok v`, and the result owns `v`.
                unsafe { LeanMake::new(self.rt) }.ctor(1, &[v], &[])
            }
            // SAFETY: the caller gives `kenv`.
            Err(f) => unsafe { self.error(kenv, &chk.st, Exc::Other(f.to_string())) },
        }
    }

    /// The `ConstantInfo` objects that the C++ kernel adds for an axiom, a definition, a theorem, an opaque constant or a mutual block, as new references, or `None` for the other kinds.
    ///
    /// The C++ kernel puts the `*Val` object of the declaration into the `ConstantInfo` (`constant_info(d)` in `environment.cpp`), so the call does the same. The terms keep their `mdata`, which the conversion into the store removes. The constructors `axiomDecl`, `defnDecl`, `thmDecl` and `opaqueDecl` have the tags 0 to 3, and so do `axiomInfo`, `defnInfo`, `thmInfo` and `opaqueInfo`. `mutualDefnDecl` has the tag 5 and a list of `DefinitionVal`.
    ///
    /// # Safety
    ///
    /// `decl` is a live `Declaration` object. The call does not consume it.
    unsafe fn shared_infos(&self, decl: u64) -> Option<Vec<u64>> {
        if decl & 1 == 1 {
            return None;
        }
        let tag = (self.word(decl) >> 56) as u8;
        // SAFETY: the maker gets only objects of the runtime.
        let mut m = unsafe { LeanMake::new(self.rt) };
        let mut vals = Vec::new();
        match tag {
            0..=3 => vals.push(self.field(decl, 0)),
            5 => {
                let mut l = self.field(decl, 0);
                while l & 1 == 0 {
                    vals.push(self.field(l, 0));
                    l = self.field(l, 1);
                }
            }
            _ => return None,
        }
        let info = if tag == 5 { 1 } else { tag };
        let infos = vals
            .into_iter()
            .map(|v| {
                // SAFETY: `v` is a field of `decl`, which is live. The constructor consumes the new reference.
                unsafe { self.rt.inc(v) };
                m.ctor(info, &[v], &[])
            })
            .collect();
        Some(infos)
    }

    /// The `ConstantInfo` object of the constant `n` of `env`, as a new reference, or `None`.
    ///
    /// # Safety
    ///
    /// `env` is a live `Kernel.Environment` object. The call does not consume it.
    unsafe fn lookup(&self, env: u64, st: &Store, n: NameId) -> Option<u64> {
        let name = {
            // SAFETY: the encoder gives the maker only objects that it made.
            let mut m = unsafe { LeanMake::new(self.rt) };
            Encoder::new(&mut m, st).name(n)
        };
        // SAFETY: the caller gives `env`, and the call owns `name`.
        unsafe { self.find(env, name) }
    }

    /// The `ConstantInfo` object of the constant with the `Name` object `name` in `env`, as a new reference, or `None`. The call consumes `name`.
    ///
    /// # Safety
    ///
    /// `env` is a live `Kernel.Environment` object, and the call owns a reference to the live `Name` object `name`. The call does not consume `env`.
    unsafe fn find(&self, env: u64, name: u64) -> Option<u64> {
        // SAFETY: `find?` consumes the environment and the name, so the call gives it a new reference to the environment. The result is an `Option ConstantInfo` that the call owns.
        unsafe {
            self.rt.inc(env);
            let r = (self.find)(env, name);
            if r == boxed(0) {
                return None;
            }
            let ci = self.field(r, 0);
            self.rt.inc(ci);
            self.rt.dec(r);
            Some(ci)
        }
    }

    /// The object field `i` of the constructor object `o`.
    fn field(&self, o: u64, i: u64) -> u64 {
        self.word(o + 8 + 8 * i)
    }

    /// The word at the address `a`. The word at the address of an object is its header, and the tag is the high byte.
    fn word(&self, a: u64) -> u64 {
        let mut b = [0u8; 8];
        let ok = self.h.read(a, &mut b);
        assert!(ok, "a field of a Lean object is not readable");
        u64::from_le_bytes(b)
    }

    /// Makes the mirror agree with `env` for the constants `names`, the constants of the terms `terms`, and the constants that the checker knows by name. A constant that the mirror has with the same object is not converted again. If the mirror has a constant with a different object, the walk converts the object of `env` and replaces the constant. If only the mirror has a constant, the walk removes it. The result is `Miss::Stale` if one of these constants is a constant that the checker knows by name, if the environment of the checker has a constant without an origin, or if only the mirror has the quotient.
    ///
    /// With `lazy`, the walk goes only `PRELOAD_DEPTH` steps further, as `walk` tells. `add_decl` uses this, and loads each other constant when a check looks it up (`stale_lookups`). The call makes all the names not known (`Env::known_reset`), and the walk marks each name that it finds as known. Without `lazy`, the walk goes to each constant that the check can use, so a constant of the mirror that the walk does not find has no effect on the check. The term functions use this.
    ///
    /// # Safety
    ///
    /// `env` is a live `Kernel.Environment` object. The call does not consume it.
    unsafe fn mirror_from(
        &self,
        env: u64,
        m: &mut Mirror,
        names: Vec<NameId>,
        terms: &[ExprId],
        lazy: bool,
    ) -> Result<(), Miss> {
        m.chk.env.known_reset();
        let mut queue = names;
        let chk = &m.chk;
        const_refs(&chk.st, terms, &mut HashSet::default(), &mut queue);
        let first = queue.len();
        let b = &chk.b;
        queue.extend([
            b.nat,
            b.nat_zero,
            b.nat_succ,
            b.string,
            b.string_of_list,
            b.char_,
            b.char_of_nat,
            b.list_nil,
            b.list_cons,
            b.bool_true,
            b.bool_false,
            b.eager_reduce,
            b.quot,
            b.quot_mk,
            b.quot_lift,
            b.quot_ind,
            b.eq,
            b.opt_param,
            b.auto_param,
            b.out_param,
            b.semi_out_param,
        ]);
        queue.extend(b.pin_names.iter().copied());
        let ops = b.nat_ops.clone();
        const_refs(&chk.st, &ops, &mut HashSet::default(), &mut queue);
        m.fixed = queue[first..].iter().map(|n| n.0).collect();
        // SAFETY: the caller gives `env`.
        unsafe { self.walk(env, m, queue, lazy) }?;
        let chk = &mut m.chk;
        // SAFETY: `quot_init` consumes the environment, so the call gives it a new reference.
        let init = unsafe {
            self.rt.inc(env);
            (self.quot_init)(env)
        };
        if init != 0 {
            chk.env.mark_quot_initialized();
        } else if chk.env.quot_initialized() {
            return Err(Miss::Stale);
        }
        chk.check_pins();
        Ok(())
    }

    /// The walk of `mirror_from` from the constants `queue`. The constants of `m.fixed` make the result `Miss::Stale` if the mirror does not agree with `env`. If `lazy` is false, the walk goes to all the constants that the constants of the walk refer to. If `lazy` is true, it goes at most `PRELOAD_DEPTH` steps from the names of `queue` through the converted constants, and from the fixed inductive types to their constructors.
    ///
    /// # Safety
    ///
    /// `env` is a live `Kernel.Environment` object. The call does not consume it.
    unsafe fn walk(
        &self,
        env: u64,
        m: &mut Mirror,
        queue: Vec<NameId>,
        lazy: bool,
    ) -> Result<(), Miss> {
        let Mirror {
            chk,
            origin,
            fixed,
            cache,
            ..
        } = m;
        let depth = if lazy { Some(PRELOAD_DEPTH) } else { None };
        // SAFETY: the caller gives `env`.
        unsafe {
            self.walk_parts(
                env,
                (&mut chk.st, &mut chk.env),
                (origin, fixed, cache),
                queue,
                depth,
                None,
            )
        }
    }

    /// Makes the mirror agree with the Lean environment `env` for the name `n` during a check of `add_decl` (spec perf/06.2). The source of the checker calls this for each name that is not known. The walk goes `LOAD_DEPTH` steps from the name. A constant that the mirror does not have goes to the side list of the environment (`Env::add_side`), and a constant that only the mirror has becomes hidden (`Env::hide`). A constant after `ls.before` without an origin is a new constant of the check, so the name only becomes known. If the walk does not succeed, `ls.fault` keeps the reason, and the check stops (`Env::set_missed`).
    ///
    /// # Safety
    ///
    /// `ls.env` is a live `Kernel.Environment` object. `st` and `cenv` are the store and the environment of the checker of the mirror of `ls`.
    unsafe fn load(&self, ls: &mut LoadState, st: &mut Store, cenv: &mut Env, n: NameId) {
        let t = Instant::now();
        T_LOADS.fetch_add(1, Ordering::Relaxed);
        if ls.fault.is_none() {
            // The constants of the mirror stay after the check, so their terms go to the frozen tier.
            let scratch = st.uses_scratch();
            st.set_scratch(false);
            cenv.source_on(false);
            // SAFETY: the contract of the function.
            let r = unsafe {
                self.walk_parts(
                    ls.env,
                    (st, cenv),
                    (&mut ls.origin, &mut ls.fixed, &mut ls.cache),
                    vec![n],
                    Some(LOAD_DEPTH),
                    Some(ls.before),
                )
            };
            cenv.source_on(true);
            st.set_scratch(scratch);
            if let Err(x) = r {
                ls.fault = Some(x);
            }
        }
        if ls.fault.is_some() {
            cenv.mark_known(n);
            cenv.set_missed();
        }
        add_time(&T_LOAD, t);
    }

    /// The walk of `walk` and `load` over the store and the environment of a checker and the parts of its mirror. `depth` is the number of steps of a lazy walk, or `None` for a walk to all the constants that the check can use. `during` is the number of constants before the check for a walk during a check, as `load` tells.
    ///
    /// # Safety
    ///
    /// `env` is a live `Kernel.Environment` object. The call does not consume it.
    unsafe fn walk_parts(
        &self,
        env: u64,
        (st, cenv): (&mut Store, &mut Env),
        (origin, fixed, cache): (
            &mut BTreeMap<u32, Entry>,
            &mut HashSet<u32>,
            &mut conv::Cache,
        ),
        mut queue: Vec<NameId>,
        depth: Option<u32>,
        during: Option<usize>,
    ) -> Result<(), Miss> {
        let lazy = depth.is_some();
        let mut stats = self.stats.get();
        let start = stats;
        let mut seen = HashSet::default();
        // In lazy mode, the walk goes `PRELOAD_DEPTH` steps from the names of the first queue: a converted constant with `k` steps left puts the constants that it refers to in the queue with `k - 1` steps left. The check then needs fewer passes.
        let mut roots: HashMap<u32, u32> = match depth {
            Some(k) => queue.iter().map(|n| (n.0, k)).collect(),
            None => HashMap::default(),
        };
        // The `ConstantInfo` objects of the entries that the walk replaced or removed. The walk gives back their references after the converter is dropped, so that no object of the tables of the converter is freed while the converter exists.
        let mut old = Vec::new();
        // One converter for the walk, so that the constants share the tables of the conversion. The objects of the tables stay alive while the converter exists, because each constant that the walk converts keeps its reference in `origin`, and the walk keeps the references of `old`.
        let mut conv = Converter::with_cache(&self.h, st, cache);
        let walk = 'walk: {
            while let Some(n) = queue.pop() {
                if !seen.insert(n.0) {
                    continue;
                }
                // If the walk does not stop, the mirror agrees with `env` for this name after the walk.
                cenv.mark_known(n);
                let e = origin.get(&n.0);
                if let Some(before) = during
                    && e.is_none()
                    && cenv.find_any(n) as usize > before
                {
                    // A new constant of the check.
                    continue;
                }
                // SAFETY: the caller gives `env`. The `ConstantInfo` object of an entry is live, because the entry keeps a reference to it. Its first field is the value of the constant, and the first field of the value is its `ConstantVal`, with the `Name` object of the constant. The call gives `find` a new reference to the name. This lookup does not make a new `Name` object, so it costs less than `lookup`.
                let ci = unsafe {
                    match e {
                        Some(e) => {
                            let name = self.field(self.field(self.field(e.ci, 0), 0), 0);
                            self.rt.inc(name);
                            self.find(env, name)
                        }
                        None => self.lookup(env, conv.store(), n),
                    }
                };
                match (ci, e) {
                    (None, None) => {
                        if cenv.contains(n) {
                            break 'walk Err(Miss::Stale);
                        }
                    }
                    (None, Some(_)) => {
                        // Only the mirror has the constant, for example a constant of another branch of the elaborator. The check must not find it. During a check, a removal moves the slot of another constant, so the constant becomes hidden.
                        if fixed.contains(&n.0) || cenv.find_any(n) == 0 {
                            break 'walk Err(Miss::Stale);
                        }
                        if during.is_some() {
                            cenv.hide(n);
                        } else if !cenv.remove(n) {
                            break 'walk Err(Miss::Stale);
                        }
                        if let Some(e) = origin.remove(&n.0) {
                            old.push(e.ci);
                        }
                        stats.removed += 1;
                    }
                    (Some(ci), Some(e)) if e.ci == ci => {
                        // SAFETY: the call owns `ci`, and the entry keeps a reference to the same object.
                        unsafe { self.rt.dec(ci) };
                        if !lazy {
                            queue.extend_from_slice(&e.refs);
                        } else if fixed.contains(&n.0) {
                            let s = cenv.find(n);
                            if s != 0 {
                                fixed_ctors(&cenv.at(s).kind, fixed, &mut queue);
                            }
                        }
                        stats.reused += 1;
                    }
                    (Some(ci), e) => {
                        // A constant of the mirror with a different object is replaced. `Env::add` replaces the constant with the same name.
                        let replace = e.is_some();
                        if (replace && fixed.contains(&n.0)) || (!replace && cenv.contains(n)) {
                            // SAFETY: the call owns `ci`.
                            unsafe { self.rt.dec(ci) };
                            break 'walk Err(Miss::Stale);
                        }
                        let t = Instant::now();
                        let k = conv.constant(ci);
                        // The times of `timing` are for `add_decl`, and only `add_decl` uses a lazy walk.
                        if lazy {
                            add_time(&T_IMPORT, t);
                        }
                        let k = match k {
                            Ok(k) => k,
                            Err(f) => {
                                // SAFETY: the call owns `ci`.
                                unsafe { self.rt.dec(ci) };
                                break 'walk Err(Miss::Fault(f.to_string()));
                            }
                        };
                        let refs = if lazy {
                            if fixed.contains(&n.0) {
                                fixed_ctors(&k.kind, fixed, &mut queue);
                            }
                            let left = roots.get(&n.0).copied().unwrap_or(0);
                            if left > 0 {
                                for r in direct_refs(conv.store(), &k) {
                                    let e = roots.entry(r.0).or_insert(0);
                                    if *e < left - 1 {
                                        *e = left - 1;
                                    }
                                    queue.push(r);
                                }
                            }
                            Vec::new()
                        } else {
                            let refs = direct_refs(conv.store(), &k);
                            queue.extend_from_slice(&refs);
                            refs
                        };
                        if during.is_some() && !replace {
                            cenv.add_side(k);
                        } else {
                            cenv.add(k);
                        }
                        // SAFETY: `ci` is a live object of this thread.
                        unsafe { self.share(ci) };
                        // The entry keeps the reference of `ci`.
                        if let Some(e) = origin.insert(n.0, Entry { ci, refs }) {
                            old.push(e.ci);
                            stats.replaced += 1;
                        } else {
                            stats.converted += 1;
                        }
                    }
                }
            }
            Ok(())
        };
        drop(conv);
        for ci in old {
            // SAFETY: the walk owns the reference of a replaced or removed entry.
            unsafe { self.rt.dec(ci) };
        }
        walk?;
        self.stats.set(stats);
        if lazy {
            T_CONVERTED.fetch_add(stats.converted - start.converted, Ordering::Relaxed);
            T_REUSED.fetch_add(stats.reused - start.reused, Ordering::Relaxed);
            T_REPLACED.fetch_add(stats.replaced - start.replaced, Ordering::Relaxed);
            T_REMOVED.fetch_add(stats.removed - start.removed, Ordering::Relaxed);
        }
        Ok(())
    }

    /// Gives `Except.error` with the exception `x`. The call consumes `env`: the exception keeps it, or the call gives it back.
    ///
    /// # Safety
    ///
    /// `env` is a live `Kernel.Environment` object.
    unsafe fn error(&self, env: u64, st: &Store, x: Exc) -> u64 {
        // SAFETY: the encoder gives the maker only objects that it made.
        let mut m = unsafe { LeanMake::new(self.rt) };
        let with_env = |m: &mut LeanMake, tag: u8, rest: &[u64]| {
            let mut objs = vec![env];
            objs.extend_from_slice(rest);
            m.ctor(tag, &objs, &[])
        };
        let o = match x {
            Exc::Unknown(n) => {
                let no = Encoder::new(&mut m, st).name(n);
                with_env(&mut m, UNKNOWN_CONSTANT, &[no])
            }
            Exc::Already(n) => {
                let no = Encoder::new(&mut m, st).name(n);
                with_env(&mut m, ALREADY_DECLARED, &[no])
            }
            Exc::ThmNotProp(n, ty) => {
                let (no, to) = {
                    let mut enc = Encoder::new(&mut m, st);
                    (enc.name(n), enc.expr(ty))
                };
                match to {
                    Ok(to) => with_env(&mut m, THM_TYPE_IS_NOT_PROP, &[no, to]),
                    Err(f) => {
                        m.dec(no);
                        m.dec(env);
                        let s = m.string(f.to_string().as_bytes());
                        m.ctor(OTHER, &[s], &[])
                    }
                }
            }
            Exc::DeclType(decl, given) => {
                let to = Encoder::new(&mut m, st).expr(given);
                match to {
                    Ok(to) => {
                        m.inc(decl);
                        with_env(&mut m, DECL_TYPE_MISMATCH, &[decl, to])
                    }
                    Err(f) => {
                        m.dec(env);
                        let s = m.string(f.to_string().as_bytes());
                        m.ctor(OTHER, &[s], &[])
                    }
                }
            }
            Exc::DeclVars(tag, name, e) => {
                m.inc(name);
                m.inc(e);
                with_env(&mut m, tag, &[name, e])
            }
            Exc::Lctx {
                tag,
                name,
                terms,
                locals,
                base,
                vars,
            } => match lctx_fields(&mut m, st, name, &terms, &locals, base, (&vars.0, &vars.1)) {
                Ok(objs) => with_env(&mut m, tag, &objs),
                Err(msg) => {
                    m.dec(env);
                    let s = m.string(msg.as_bytes());
                    m.ctor(OTHER, &[s], &[])
                }
            },
            Exc::Timeout | Exc::Memory | Exc::DeepRecursion | Exc::Interrupted | Exc::Other(_) => {
                m.dec(env);
                match x {
                    Exc::Timeout => boxed(DETERMINISTIC_TIMEOUT),
                    Exc::Interrupted => boxed(INTERRUPTED),
                    Exc::Memory => boxed(EXCESSIVE_MEMORY),
                    Exc::DeepRecursion => boxed(DEEP_RECURSION),
                    Exc::Other(msg) => {
                        let s = m.string(msg.as_bytes());
                        m.ctor(OTHER, &[s], &[])
                    }
                    _ => unreachable!(),
                }
            }
        };
        m.ctor(0, &[o], &[])
    }
}

/// The `IO.CancelToken` object of `cancel`, an `Option IO.CancelToken` object, or `None` for `none`.
///
/// # Safety
///
/// `cancel` is a live `Option IO.CancelToken` object.
unsafe fn token(cancel: u64) -> Option<u64> {
    if cancel & 1 == 1 {
        return None;
    }
    // SAFETY: `some` has one object field, at the offset 8.
    Some(unsafe { read_word(cancel + 8) })
}

/// Reads the word at `addr`. Another thread can write the word, so the read is atomic.
///
/// # Safety
///
/// `addr` is the address of an aligned word of a live Lean object.
unsafe fn read_word(addr: u64) -> u64 {
    let p = core::ptr::with_exposed_provenance_mut::<u64>(addr as usize);
    // SAFETY: the contract of the function. Lean writes the word with a store of one word, so an atomic read sees the old or the new value.
    unsafe { AtomicU64::from_ptr(p) }.load(Ordering::Acquire)
}

/// Tells if the cancel token `tk` is set. The C++ kernel reads the flag in the same way: `IO.CancelToken` has the fields `promise` and `setRef`, and `setRef` is an `IO.Ref Bool` with the value at the offset 8.
///
/// # Safety
///
/// `tk` is a live `IO.CancelToken` object.
unsafe fn is_set(tk: u64) -> bool {
    // SAFETY: the field `setRef` is at the offset 16, and the value of a reference is at the offset 8.
    let v = unsafe { read_word(read_word(tk + 16) + 8) };
    // A `Bool` is a boxed scalar: `false` is 1 and `true` is 3.
    v >> 1 != 0
}

/// The result of a check on a worker thread: the checker, the declaration and the fault.
type Checked = (Checker, Decl, Option<Fault>);

/// A check for a worker thread, and the channel of its messages.
type Job = (Checker, Decl, mpsc::Sender<Msg>);

/// The worker threads of `check_with_token` that have no check. Each sender gives a check to one of them. A worker thread puts its sender back before it sends the result of its check, so the next call can use it again.
static WORKERS: Mutex<Vec<mpsc::Sender<Job>>> = Mutex::new(Vec::new());

/// Makes a worker thread for `check_with_token`, and gives the sender of its checks. The thread stays until the process stops.
fn start_worker() -> std::io::Result<mpsc::Sender<Job>> {
    let (jobs, rx) = mpsc::channel::<Job>();
    let me = jobs.clone();
    std::thread::Builder::new()
        .name("rulean-check".to_string())
        .stack_size(CHECK_STACK_BYTES)
        .spawn(move || {
            for (mut chk, d, tx) in rx {
                let f = chk.add_decl(&d);
                WORKERS
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .push(me.clone());
                // The receiver is gone if the token was set. The result is then not necessary.
                let _ = tx.send(Msg::Done(Box::new((chk, d, f))));
            }
        })?;
    Ok(jobs)
}

/// Checks `d` on a worker thread and reads the cancel token `tk` on the calling thread until the check stops. The result is `Exc::Interrupted` if the token is set first. The check then continues on its thread until it stops, and the call discards its result. The worker threads stay after a check, so a call makes a new thread only if all the worker threads have a check.
///
/// The source of the checker sends each name that it gets to the calling thread, which makes the mirror agree for the name with `k.load` and the state `ls` (spec perf/06.2). The worker thread waits for the answer, so only one thread uses the store and the environment of the checker at a time. After the call returns, a name of the source gets no answer, so the check stops at its next lookup and uses no Lean object.
///
/// If the process cannot make a thread, the result is `Exc::Other` with the reason.
///
/// # Safety
///
/// `tk` is a live `IO.CancelToken` object during the call. `ls.env` is a live `Kernel.Environment` object.
unsafe fn check_with_token(
    k: &Kernel<'_>,
    ls: &mut LoadState,
    chk: Checker,
    d: Decl,
    tk: u64,
) -> Result<(Checker, Decl, Option<Fault>), Exc> {
    // SAFETY: the contract of the function.
    if unsafe { is_set(tk) } {
        return Err(Exc::Interrupted);
    }
    let (tx, rx) = mpsc::channel();
    let (answer, answers) = mpsc::channel();
    let mut chk = chk;
    chk.src.remote = Some(Remote {
        tx: tx.clone(),
        rx: answers,
    });
    let mut job = (chk, d, tx);
    loop {
        let idle = WORKERS.lock().unwrap_or_else(|e| e.into_inner()).pop();
        let worker = match idle {
            Some(w) => w,
            None => start_worker()
                .map_err(|e| Exc::Other(format!("cannot make the thread of the check: {e}")))?,
        };
        match worker.send(job) {
            Ok(()) => break,
            // The thread of this sender is gone, so the call gives the check to another thread.
            Err(mpsc::SendError(j)) => job = j,
        }
    }
    loop {
        match rx.recv_timeout(POLL) {
            Ok(Msg::Done(r)) => {
                let (mut chk, d, f) = *r;
                chk.src.remote = None;
                return Ok((chk, d, f));
            }
            Ok(Msg::Load(st, e, n)) => {
                // SAFETY: the worker thread gives the addresses of the store and of the environment of its checker, and it waits for the answer, so this thread is the only user. The caller gives `ls`.
                unsafe { k.load(ls, &mut *(st as *mut Store), &mut *(e as *mut Env), n) };
                let _ = answer.send(());
            }
            Err(RecvTimeoutError::Timeout) => {}
            // The thread stopped without a result, because the check panicked. The call stops in the same way.
            Err(RecvTimeoutError::Disconnected) => panic!("the check of the declaration panicked"),
        }
        // SAFETY: the contract of the function.
        if unsafe { is_set(tk) } {
            return Err(Exc::Interrupted);
        }
    }
}

/// The exception of the fault `f` of the declaration `d`. `decl` is the `Declaration` object of `d`.
fn exception(chk: &mut Checker, d: &Decl, f: Fault, decl: u64) -> Exc {
    let kind = f.kind;
    match kind {
        ErrorKind::UnknownConst => {
            let mut names = Vec::new();
            const_refs(&chk.st, &decl_terms(d), &mut HashSet::default(), &mut names);
            match names.into_iter().find(|&n| !chk.env.contains(n)) {
                Some(n) => Exc::Unknown(n),
                None => Exc::Other(message(kind)),
            }
        }
        ErrorKind::AlreadyDeclared => match already_declared(chk, d) {
            Some(n) => Exc::Already(n),
            None => Exc::Other(message(kind)),
        },
        ErrorKind::UnsafeUse | ErrorKind::PartialUse => {
            Exc::Other(use_message(&chk.st, f).unwrap_or_else(|| message(kind)))
        }
        ErrorKind::NatTooLarge | ErrorKind::CountTooLarge => Exc::Other(nat_message(&chk.st, f)),
        ErrorKind::BadMutual
        | ErrorKind::BadInductive
        | ErrorKind::NestedPrefix
        | ErrorKind::NonUniformOcc
        | ErrorKind::BadCtor => {
            Exc::Other(cpp_message(&chk.st, d, f).unwrap_or_else(|| message(kind)))
        }
        ErrorKind::TheoremNotProp => match d {
            Decl::Thm(t) => Exc::ThmNotProp(t.name, t.ty),
            _ => Exc::Other(message(kind)),
        },
        // The C++ kernel gives the declaration and the type of the value. `Fault::at` is the value of the declaration. The fault of a `let` has its expected type in `Fault::ty2`.
        ErrorKind::DefTypeMismatch
            if f.ty2 == chk.dummy() && f.ty1 != chk.dummy() && decl_values(d).contains(&f.at) =>
        {
            Exc::DeclType(decl, f.ty1)
        }
        ErrorKind::Heartbeat => Exc::Timeout,
        ErrorKind::MemoryLimit => Exc::Memory,
        ErrorKind::DeepRecursion => Exc::DeepRecursion,
        _ => lctx_exception(chk, f, &[], None, (&[], &Far::default()))
            .unwrap_or_else(|| Exc::Other(message(kind))),
    }
}

/// The exception of a term function that fails with the fault `f`. `terms` are the types and the values of the local context and the terms of the call. `known` is the `FVarId` of each free variable of the local context of the call.
fn term_exception(
    chk: &mut Checker,
    terms: &[ExprId],
    f: Fault,
    known: &[NameId],
    (lctx, lmvars, far): (u64, &[(NameId, u64)], &Far),
) -> Exc {
    let kind = f.kind;
    match kind {
        ErrorKind::UnknownConst => {
            let mut names = Vec::new();
            const_refs(&chk.st, terms, &mut HashSet::default(), &mut names);
            match names.into_iter().find(|&n| !chk.env.contains(n)) {
                Some(n) => Exc::Unknown(n),
                None => Exc::Other(message(kind)),
            }
        }
        ErrorKind::UnsafeUse | ErrorKind::PartialUse => {
            Exc::Other(use_message(&chk.st, f).unwrap_or_else(|| message(kind)))
        }
        ErrorKind::NatTooLarge | ErrorKind::CountTooLarge => Exc::Other(nat_message(&chk.st, f)),
        ErrorKind::Heartbeat => Exc::Timeout,
        ErrorKind::MemoryLimit => Exc::Memory,
        ErrorKind::DeepRecursion => Exc::DeepRecursion,
        _ => lctx_exception(chk, f, known, Some(lctx), (lmvars, far))
            .unwrap_or_else(|| Exc::Other(message(kind))),
    }
}

/// The exception of a kind with a local context, as the C++ kernel gives it: `typeExpected`, `funExpected`, `appTypeMismatch`, `letTypeMismatch` or `invalidProj`. It is `None` for the other kinds, and if the fault does not have a term that the exception needs. `known` is the `FVarId` of each free variable of the local context of the call, and `lctx` is the `LocalContext` object of the call, if there is one. `lmvars` has the level metavariables of the call, as `Converter::level_mvars` gives them, and `far` has the far free variables of the call, as `Converter::far_fvars` gives them.
fn lctx_exception(
    chk: &mut Checker,
    f: Fault,
    known: &[NameId],
    lctx: Option<u64>,
    (lmvars, far): (&[(NameId, u64)], &Far),
) -> Option<Exc> {
    let (tag, name, terms) = match f.kind {
        ErrorKind::TypeExpected => (TYPE_EXPECTED, None, vec![f.at]),
        ErrorKind::FunctionExpected => (FUN_EXPECTED, None, vec![f.at]),
        ErrorKind::InvalidProj => (INVALID_PROJ, None, vec![f.at]),
        ErrorKind::AppTypeMismatch => (APP_TYPE_MISMATCH, None, vec![f.at, f.ty1, f.ty2]),
        // The fault of a `let` is at the `let` term, and it has the type of the value and the expected type.
        ErrorKind::DefTypeMismatch => match chk.st.node(f.at) {
            Expr::Let(l) => (LET_TYPE_MISMATCH, Some(l.name), vec![f.ty1, f.ty2]),
            _ => return None,
        },
        _ => return None,
    };
    if terms.contains(&chk.dummy()) {
        return None;
    }
    Some(Exc::Lctx {
        tag,
        name,
        terms,
        locals: local_context(chk, known),
        base: lctx.map(|o| (o, known.len())),
        vars: Box::new((lmvars.to_vec(), far.clone())),
    })
}

/// The local context of the checker. The free variables of the levels below `known.len()` have the `FVarId` of `known`. The checker made the other free variables, and they get the names `_kernel_fresh.N`, as the C++ kernel gives them. The free variables of `known` are always in scope.
fn local_context(chk: &mut Checker, known: &[NameId]) -> Vec<Local> {
    let anon = chk.st.anon();
    let fresh = chk.st.name_str_bytes(anon, b"_kernel_fresh");
    let mut live = vec![false; chk.local_count()];
    for &lvl in chk.scope() {
        live[lvl as usize] = true;
    }
    for v in live.iter_mut().take(known.len()) {
        *v = true;
    }
    (0..chk.local_count())
        .map(|i| {
            let (user, info, ty, value) = chk.local(i);
            let id = match known.get(i) {
                Some(&n) => n,
                None => chk.st.name_num(fresh, (i - known.len()) as u64),
            };
            Local {
                id,
                user,
                info,
                ty,
                value,
                live: live[i],
            }
        })
        .collect()
}

/// The fields after the environment of an exception with a local context: the `LocalContext` object, the name if there is one, and the terms. The `LocalContext` object is `base` with the other declarations of `locals`, or the declarations of `locals` if there is no `base`. The result has new references. `lmvars` and `far` are the level metavariables and the far free variables of the call. If a term cannot be encoded, the result is the message.
fn lctx_fields(
    m: &mut LeanMake,
    st: &Store,
    name: Option<NameId>,
    terms: &[ExprId],
    locals: &[Local],
    base: Option<(u64, usize)>,
    (lmvars, far): (&[(NameId, u64)], &Far),
) -> Result<Vec<u64>, String> {
    let skip = base.map_or(0, |(_, n)| n);
    let mut parts = Vec::new();
    for l in locals[skip..].iter().filter(|l| l.live) {
        parts.extend([Part::Name(l.id), Part::Name(l.user), Part::Term(l.ty)]);
        parts.extend(l.value.map(Part::Term));
    }
    parts.extend(name.map(Part::Name));
    parts.extend(terms.iter().map(|&t| Part::Term(t)));
    let mut objs = Vec::with_capacity(parts.len());
    let mut fault = None;
    {
        let fvars = locals.iter().map(|l| l.id).collect();
        let mut enc = Encoder::new(m, st)
            .with_fvars(fvars)
            .with_far(far.clone())
            .with_level_mvars(lmvars);
        for p in parts {
            match p {
                Part::Name(n) => objs.push(enc.name(n)),
                Part::Term(t) => match enc.expr(t) {
                    Ok(o) => objs.push(o),
                    Err(f) => {
                        fault = Some(f.to_string());
                        break;
                    }
                },
            }
        }
    }
    if let Some(msg) = fault {
        for o in objs {
            m.dec(o);
        }
        return Err(msg);
    }
    let mut it = objs.into_iter();
    let mut next = || it.next().expect("an object for each part");
    let mut lctx = match base {
        Some((o, _)) => {
            m.inc(o);
            o
        }
        None => m.local_ctx_empty(),
    };
    for l in locals[skip..].iter().filter(|l| l.live) {
        let (id, user, ty) = (next(), next(), next());
        lctx = match l.value {
            Some(_) => {
                let v = next();
                m.local_ctx_let(lctx, id, user, ty, v)
            }
            None => m.local_ctx_local(lctx, id, user, ty, l.info),
        };
    }
    let mut out = vec![lctx];
    out.extend(it);
    Ok(out)
}

/// The name of an `alreadyDeclared` exception of `d`: the first name that `d` declares and that the environment has. If there is none, it is the first name of an inductive block that is also an earlier name of the block, in the order of `add_inductive_fn`: the types, the constructors and the recursors. For example, a constructor `X.rec` of the type `X` has the name of the recursor of `X`.
fn already_declared(chk: &mut Checker, d: &Decl) -> Option<NameId> {
    let names = declared_names(chk, d);
    if let Some(&n) = names.iter().find(|&&n| chk.env.contains(n)) {
        return Some(n);
    }
    let mut all = names;
    if let Decl::Induct(b) = d {
        for t in &b.types {
            let rec = chk.st.name_str_bytes(t.name, b"rec");
            all.push(rec);
        }
    }
    all.iter()
        .enumerate()
        .find(|&(i, n)| all[..i].contains(n))
        .map(|(_, &n)| n)
}

/// The text of `name` as the C++ kernel writes it in a message.
fn name_string(st: &Store, n: NameId) -> String {
    String::from_utf8_lossy(&st.name_text(n)).into_owned()
}

/// The message of the C++ kernel for the fault `f` of `d`, for the kinds that give `other` with a name or a reason in the message. The result is `None` if the call cannot find the name or the reason.
fn cpp_message(st: &Store, d: &Decl, f: Fault) -> Option<String> {
    match (f.kind, d) {
        // The checks of `environment::add_mutual`, in its order.
        (ErrorKind::BadMutual, Decl::Mutual(ds)) => {
            let head = ds.first()?;
            if head.safety == Safety::Safe {
                return Some(
                    "invalid mutual definition, declaration is not tagged as unsafe/partial"
                        .to_string(),
                );
            }
            for (i, v) in ds.iter().enumerate() {
                if v.safety != head.safety {
                    return Some("invalid mutual definition, declarations must have the same safety annotation".to_string());
                }
                if v.lparams != head.lparams {
                    return Some("invalid mutual definition, declarations must have the same universe level parameters".to_string());
                }
                if ds[..i].iter().any(|w| w.name == v.name) {
                    return Some(format!(
                        "invalid mutual definition, duplicate declaration name '{}'",
                        name_string(st, v.name)
                    ));
                }
            }
            None
        }
        // `check_no_nested_aux` checks the type of each inductive type and then the type of each of its constructors. `Fault::at` is the term that it checks.
        (ErrorKind::NestedPrefix, Decl::Induct(b)) => {
            let n = b.types.iter().find_map(|t| {
                if t.ty == f.at {
                    return Some(t.name);
                }
                t.ctors.iter().find_map(|&c| {
                    b.ctors
                        .iter()
                        .find(|k| k.name == c && k.ty == f.at)
                        .map(|k| k.name)
                })
            })?;
            Some(format!(
                "invalid declaration '{}', it uses the reserved prefix '_nested'",
                name_string(st, n)
            ))
        }
        // `get_params` of `elim_nested_inductive_fn` reads the parameters of the first inductive type and of each constructor, before the other checks. It does not reduce the type, so a `let` before a parameter is not a parameter. `Fault::at` is the type that it reads.
        (ErrorKind::BadInductive, Decl::Induct(b)) => {
            let first = b.types.first()?;
            let read = first.ty == f.at || b.ctors.iter().any(|c| c.ty == f.at);
            let mut t = f.at;
            let mut k = 0;
            while let Expr::Pi(p) = st.node(t) {
                k += 1;
                t = p.body;
            }
            (read && k < first.num_params).then(|| {
                "invalid inductive datatype declaration, incorrect number of parameters".to_string()
            })
        }
        // `check_constructors` checks the constructors of each inductive type in their order. A duplicate name has the dummy term in `Fault::ty1` and in `Fault::ty2`, and the first duplicate is the name of the fault. Otherwise `Fault::at` is the type of the constructor, and the first constructor with this type has the return type that is not valid.
        (ErrorKind::BadCtor, Decl::Induct(b)) => {
            if f.ty1 == f.ty2 {
                let n = b.types.iter().find_map(|t| {
                    (1..t.ctors.len())
                        .find(|&i| t.ctors[..i].contains(&t.ctors[i]))
                        .map(|i| t.ctors[i])
                })?;
                Some(format!(
                    "duplicate constructor name '{}'",
                    name_string(st, n)
                ))
            } else {
                let n = b.ctors.iter().find(|c| c.ty == f.at)?.name;
                Some(format!("invalid return type for '{}'", name_string(st, n)))
            }
        }
        // `check_uniform_ind_occs`. `Fault::at` is the occurrence, and its head is the inductive type.
        (ErrorKind::NonUniformOcc, Decl::Induct(_)) => match st.node(expr::app_fn(st, f.at)) {
            Expr::Const(n, _) => Some(format!(
                "invalid occurrence of datatype '{}' being declared: it must be applied to the parameters and universe levels of the mutual declaration",
                name_string(st, n)
            )),
            _ => None,
        },
        _ => None,
    }
}

/// The message of `infer_constant` for a use of an unsafe or partial constant. `Fault::at` is the constant. It is `None` for the other kinds.
fn use_message(st: &Store, f: Fault) -> Option<String> {
    let Expr::Const(n, _) = st.node(f.at) else {
        return None;
    };
    let s = match f.kind {
        ErrorKind::UnsafeUse => "invalid declaration, it uses unsafe declaration",
        ErrorKind::PartialUse => {
            "invalid declaration, safe declaration must not contain partial declaration"
        }
        _ => return None,
    };
    Some(format!("{s} '{}'", name_string(st, n)))
}

/// The message of `other` for a fault of the `Nat` size guard, as the C++ kernel gives it. The guard of `Nat.pow` has its own message. `Fault::at` is the application of the operation, or the literal for the guard of `infer_lit`.
fn nat_message(st: &Store, f: Fault) -> String {
    let op = match st.node(expr::app_fn(st, f.at)) {
        Expr::Const(n, _) => name_string(st, n),
        _ => String::new(),
    };
    let more = "increase the LEAN_NAT_MAX_SIZE environment variable to allow it";
    if f.kind == ErrorKind::CountTooLarge {
        format!(
            "the kernel refused to evaluate `{op}` because its second argument does not fit in a 32-bit unsigned integer"
        )
    } else if op == "Nat.pow" {
        format!(
            "the kernel refused to evaluate `Nat.pow` because the result would exceed the maximum numeral size; {more}"
        )
    } else {
        format!("the kernel refused a `Nat` numeral because its size exceeds the maximum; {more}")
    }
}

/// The message of `other` for a rejection of the kind `kind`. The elaborator writes `(kernel)` before it.
fn message(kind: ErrorKind) -> String {
    let s = match kind {
        ErrorKind::LooseBVar => "type checker does not support loose bound variables",
        ErrorKind::UnknownConst => "unknown constant",
        ErrorKind::UnknownFVar => "unknown free variable",
        ErrorKind::LevelCount => "incorrect number of universe levels parameters",
        ErrorKind::UnsafeUse => "invalid declaration, it uses unsafe declaration",
        ErrorKind::PartialUse => "safe declaration must not contain partial declaration",
        ErrorKind::UndefLevelParam => "invalid reference to undefined universe level parameter",
        ErrorKind::TypeExpected => "type expected",
        ErrorKind::FunctionExpected => "function expected",
        ErrorKind::AppTypeMismatch => "application type mismatch",
        ErrorKind::DefTypeMismatch => "declaration type mismatch",
        ErrorKind::InvalidProj => "invalid projection",
        ErrorKind::AlreadyDeclared => "already declared",
        ErrorKind::DuplicateLevelParam => "duplicate universe level parameter",
        ErrorKind::FreeVar => "declaration has free variables",
        ErrorKind::TheoremNotProp => "type of theorem is not a proposition",
        ErrorKind::BadMutual => "invalid mutual definition",
        ErrorKind::BadQuot => "failed to initialize quot module",
        _ => return format!("rulean rejects the declaration ({kind:?})"),
    };
    format!("{s} (rulean)")
}

/// The names of the constants that `d` declares, before the names that the check makes.
fn declared_names(chk: &Checker, d: &Decl) -> Vec<NameId> {
    match d {
        Decl::Axiom(a) => vec![a.name],
        Decl::Defn(x) => vec![x.name],
        Decl::Thm(t) => vec![t.name],
        Decl::Opaque(o) => vec![o.name],
        Decl::Quot(_) => vec![chk.b.quot, chk.b.quot_mk, chk.b.quot_lift, chk.b.quot_ind],
        Decl::Induct(b) => b
            .types
            .iter()
            .map(|t| t.name)
            .chain(b.ctors.iter().map(|c| c.name))
            .collect(),
        Decl::Mutual(ds) => ds.iter().map(|x| x.name).collect(),
    }
}

/// Adds the constructors of an inductive type that the checker knows by name to `fixed` and to `queue`. A pin reads the types of these constructors (05.8).
fn fixed_ctors(kind: &ConstKind, fixed: &mut HashSet<u32>, queue: &mut Vec<NameId>) {
    if let ConstKind::Induct(i) = kind {
        for c in &i.ctors {
            if fixed.insert(c.0) {
                queue.push(*c);
            }
        }
    }
}

/// The names at the start of the walk of the mirror for `d`: the names of `declared_names`, and for an inductive block, the names of the recursors that the check makes. These are `I.rec` for each type `I`, and `main.rec_1`, `main.rec_2` and so on for the auxiliary types of a nested block, while the mirror has them. Thus the walk replaces or removes a recursor of the mirror that the Lean environment does not have, and the check does not find it as an earlier constant.
fn walk_names(chk: &mut Checker, d: &Decl) -> Vec<NameId> {
    let mut names = declared_names(chk, d);
    if let Decl::Induct(b) = d {
        for t in &b.types {
            names.push(rulean_core::names::rec_name(&mut chk.st, t.name));
        }
        if let Some(t) = b.types.first() {
            let main = rulean_core::names::rec_name(&mut chk.st, t.name);
            let mut i = 1;
            loop {
                let n = rulean_core::names::append_index(&mut chk.st, main, i);
                if !chk.env.contains(n) {
                    break;
                }
                names.push(n);
                i += 1;
            }
        }
    }
    names
}

/// The names of the constants of `d`, without the names that the check makes. The quotient gives no names.
fn decl_names(d: &Decl) -> Vec<NameId> {
    match d {
        Decl::Axiom(a) => vec![a.name],
        Decl::Defn(x) => vec![x.name],
        Decl::Thm(t) => vec![t.name],
        Decl::Opaque(o) => vec![o.name],
        Decl::Quot(_) => Vec::new(),
        Decl::Induct(b) => b
            .types
            .iter()
            .map(|t| t.name)
            .chain(b.ctors.iter().map(|c| c.name))
            .collect(),
        Decl::Mutual(ds) => ds.iter().map(|x| x.name).collect(),
    }
}

/// The values of the definitions, the theorems and the opaque constants of `d`.
fn decl_values(d: &Decl) -> Vec<ExprId> {
    match d {
        Decl::Defn(x) => vec![x.value],
        Decl::Thm(t) => vec![t.value],
        Decl::Opaque(o) => vec![o.value],
        Decl::Mutual(ds) => ds.iter().map(|x| x.value).collect(),
        Decl::Axiom(_) | Decl::Quot(_) | Decl::Induct(_) => Vec::new(),
    }
}

/// The terms of `d`.
fn decl_terms(d: &Decl) -> Vec<ExprId> {
    match d {
        Decl::Axiom(a) => vec![a.ty],
        Decl::Defn(x) => vec![x.ty, x.value],
        Decl::Thm(t) => vec![t.ty, t.value],
        Decl::Opaque(o) => vec![o.ty, o.value],
        Decl::Quot(_) => Vec::new(),
        Decl::Induct(b) => b
            .types
            .iter()
            .map(|t| t.ty)
            .chain(b.ctors.iter().map(|c| c.ty))
            .collect(),
        Decl::Mutual(ds) => ds.iter().flat_map(|x| [x.ty, x.value]).collect(),
    }
}

/// The field `all` of the constant `n` that `d` declares.
fn all_of(d: &Decl, n: NameId) -> Vec<NameId> {
    match d {
        Decl::Defn(x) => x.all.clone(),
        Decl::Thm(t) => t.all.clone(),
        Decl::Opaque(o) => o.all.clone(),
        Decl::Mutual(ds) => ds
            .iter()
            .find(|x| x.name == n)
            .map(|x| x.all.clone())
            .unwrap_or_default(),
        _ => Vec::new(),
    }
}

/// The constants that the constant `k` refers to, each one time.
fn direct_refs(st: &Store, k: &ConstInfo) -> Vec<NameId> {
    let mut out = Vec::new();
    const_info_refs(st, k, &mut HashSet::default(), &mut out);
    out.sort_by_key(|n| n.0);
    out.dedup();
    out
}

/// Pushes the names of the constants that `k` refers to.
fn const_info_refs(st: &Store, k: &ConstInfo, seen: &mut HashSet<Raw>, out: &mut Vec<NameId>) {
    let mut es = vec![k.ty];
    match &k.kind {
        ConstKind::Defn { value, .. } | ConstKind::Thm { value } | ConstKind::Opaque { value } => {
            es.push(*value)
        }
        ConstKind::Axiom | ConstKind::Quot { .. } => {}
        ConstKind::Induct(i) => {
            out.extend(i.all.iter().copied());
            out.extend(i.ctors.iter().copied());
        }
        ConstKind::Ctor(c) => out.push(c.induct),
        ConstKind::Rec(r) => {
            out.extend(r.all.iter().copied());
            for rule in &r.rules {
                out.push(rule.ctor);
                es.push(rule.rhs);
            }
        }
    }
    const_refs(st, &es, seen, out);
}

/// Pushes the names of the constants and the projection structures in the terms `es`. A term in `seen` is not visited again.
fn const_refs(st: &Store, es: &[ExprId], seen: &mut HashSet<Raw>, out: &mut Vec<NameId>) {
    let mut stack: Vec<ExprId> = es.to_vec();
    while let Some(e) = stack.pop() {
        if !seen.insert(e.0) {
            continue;
        }
        match st.node(e) {
            Expr::Const(n, _) => out.push(n),
            Expr::App(f, a) => stack.extend([f, a]),
            Expr::Lam(b) | Expr::Pi(b) => stack.extend([b.dom, b.body]),
            Expr::Let(l) => stack.extend([l.ty, l.value, l.body]),
            Expr::Proj(p) => {
                out.push(p.struct_name);
                stack.push(p.expr);
            }
            Expr::FVar(_, ty) => stack.push(ty),
            Expr::BVar(_) | Expr::Sort(_) | Expr::Lit(_) => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Engine, NAT_MAX_BYTES, Timing, engine_of, nat_max_size};

    #[test]
    fn the_engine_is_f_unless_the_variable_is_r() {
        assert_eq!(engine_of(None), Engine::F);
        assert_eq!(engine_of(Some("R".as_ref())), Engine::R);
        assert_eq!(engine_of(Some("F".as_ref())), Engine::F);
        assert_eq!(engine_of(Some("r".as_ref())), Engine::F);
    }

    #[test]
    fn the_nat_bound_is_read_as_strtoull_reads_it() {
        let d = NAT_MAX_BYTES;
        for (v, want) in [
            (None, d),
            (Some(None), d),
            (Some(Some("16")), 16),
            (Some(Some(" \t+16")), 16),
            (Some(Some("0")), 0),
            (Some(Some("-1")), u64::MAX),
            (Some(Some("99999999999999999999")), u64::MAX),
            (Some(Some("")), d),
            (Some(Some("+")), d),
            (Some(Some("16 ")), d),
            (Some(Some("16k")), d),
            (Some(Some("0x10")), d),
            (Some(Some("+-16")), d),
        ] {
            assert_eq!(nat_max_size(v), want, "{v:?}");
        }
    }

    #[test]
    fn the_timing_line_has_the_percentage_of_the_cpp_kernel() {
        let t = Timing {
            decls: 3,
            decl_ns: 1_000_000,
            mirror_ns: 4_000_000,
            import_ns: 3_000_000,
            check_ns: 7_000_000,
            result_ns: 1_000_000,
            cpp_ns: 20_000_000,
            converted: 5,
            reused: 9,
            replaced: 2,
            removed: 1,
            rebuilds: 0,
            rechecks: 4,
            recheck_ns: 2_000_000,
            loads: 3,
            load_ns: 1_500_000,
        };
        assert_eq!(
            t.report(),
            "rulean-ffi timing: 3 declarations, declarations 1.0 ms, mirror 4.0 ms (conversion 3.0 ms, 5 converted, 9 reused, 2 replaced, 1 removed, 0 rebuilds), check 7.0 ms (4 rechecks, 2.0 ms in the checks that ran again, 3 lookups of the source, 1.5 ms in the source), results 1.0 ms, C++ kernel 20.0 ms, conversion 10.0% of the C++ kernel, 15.0% with the walk, 30.0% with the mirror"
        );
        let t = Timing { cpp_ns: 0, ..t };
        assert!(!t.report().contains('%'));
    }
}
