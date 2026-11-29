//! The source of the constants of a check (spec perf/06.2).
//!
//! The checker looks up each constant in its environment. With the source of the environment on (`Env::source_on`), the checker first gives each name that is not known to its source. The source can add the constant, replace it, or hide it, and then it makes the name known. So each lookup of the check sees the constants of the source, and the check runs one time. The source of `rulean-ffi` reads the Lean environment of the call. The command line and the tests use `NoSource`, which does nothing, and the source of their environments is off.

use crate::env::Env;
use rulean_store::{Base, NameId, NoBase, Store};

/// A source of constants. `load` makes the environment agree with the source for the name `n`, and it makes the name known (`Env::mark_known` or `Env::hide`). If it cannot do this, it calls `Env::set_missed`, and the check stops with the fault `Missed`. A constant that it adds goes to the frozen tier of the store.
pub trait Source<B: Base = NoBase> {
    fn load(&mut self, st: &mut Store<B>, env: &mut Env, n: NameId);
}

/// The source that does nothing. A checker with this source looks up its environment only.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct NoSource;

impl<B: Base> Source<B> for NoSource {
    fn load(&mut self, _st: &mut Store<B>, _env: &mut Env, _n: NameId) {}
}
