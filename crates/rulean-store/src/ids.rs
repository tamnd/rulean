//! The handles of the store (spec 04.2.1 and 04.3).
//!
//! Every object of the store is a `u32` handle. Equal handles mean equal objects, because each table interns its objects.

/// A handle to an interned byte string.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct StrId(pub u32);

/// A handle to a name. `NameId(0)` is the anonymous name.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct NameId(pub u32);

/// A handle to a universe level. `LevelId(0)` is the level zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct LevelId(pub u32);

/// A handle to a list of levels. `LevelListId(0)` is the empty list.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct LevelListId(pub u32);

/// A handle to an interned natural number literal.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct NatId(pub u32);

/// The kind of an expression node. The value is the code of the kind in an `ExprId`, and the number of its arrays in the store.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind {
    BVar = 0,
    Sort = 1,
    Const = 2,
    App = 3,
    Lam = 4,
    Pi = 5,
    Let = 6,
    Lit = 7,
    Proj = 8,
    FVar = 9,
}

/// The number of expression kinds.
pub const KIND_COUNT: usize = 10;

/// The tier of an expression (spec 04.8).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tier {
    /// Input terms and the environment. It lives for the whole run.
    Frozen,
    /// Terms that a worker makes while it checks one declaration.
    Scratch,
}

/// The integer type of an `ExprId`: `u32`, or `u64` with the `wide` feature.
#[cfg(not(feature = "wide"))]
pub type Raw = u32;
/// The integer type of an `ExprId`: `u32`, or `u64` with the `wide` feature.
#[cfg(feature = "wide")]
pub type Raw = u64;

/// `x` as a value of the handle type.
#[allow(
    clippy::unnecessary_cast,
    reason = "`Raw` is `u32` without the `wide` feature"
)]
pub const fn raw(x: u32) -> Raw {
    x as Raw
}

/// The low 32 bits of `x`. The caller knows that `x` is a `u32` value, for example a value that `raw` gave.
#[allow(
    clippy::unnecessary_cast,
    reason = "`Raw` is `u32` without the `wide` feature"
)]
pub const fn low(x: Raw) -> u32 {
    x as u32
}

/// The number of bits of the index field of an `ExprId` below the 4-bit code field.
pub const INDEX_BITS: u32 = Raw::BITS - 5;

/// The number of nodes in one block of a kind: 2^27, or 2^59 with the `wide` feature. Each kind has one block in a tier, and `App` has 7 blocks (`max_index`).
pub const MAX_INDEX: Raw = 1 << INDEX_BITS;

/// The first code of the extra blocks of `App`. The codes 0 to 9 are the numbers of the kinds, and the codes 10 to 15 are the blocks 1 to 6 of `App`.
pub const APP_CODE: u32 = 10;

/// The handle that stands for the value of a theorem that the parse did not read (spec perf/20.5). The check of the theorem reads the value again. It is not the handle of a node, because `max_index` stops 2 indices before it.
pub const LAZY: ExprId = ExprId(Raw::MAX - 1);

/// A handle to an expression (spec 04.2.1 and perf/17).
///
/// ```text
/// bit 31      : tier (0 = frozen, 1 = scratch)
/// bits 27..30 : code (0..9: the kind, 10..15: a block of App)
/// bits 0..26  : index into the block
/// ```
///
/// The code of a node is the number of its kind, and its index is the index into the array of the kind. An `App` node with an index of `MAX_INDEX` or more has the code `APP_CODE - 1 + index / MAX_INDEX` and the index `index % MAX_INDEX`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ExprId(pub Raw);

impl ExprId {
    /// The handle of node `index` of `kind` in `tier`. The caller makes sure that `index < max_index(kind)`.
    pub fn new(tier: Tier, kind: Kind, index: Raw) -> ExprId {
        let t: Raw = match tier {
            Tier::Frozen => 0,
            Tier::Scratch => 1,
        };
        let block = index >> INDEX_BITS;
        let code = if block == 0 {
            kind as Raw
        } else {
            raw(APP_CODE - 1) + block
        };
        ExprId((t << (Raw::BITS - 1)) | (code << INDEX_BITS) | (index & (MAX_INDEX - 1)))
    }

    /// The kind of the node. It needs no memory load.
    pub fn kind(self) -> Kind {
        kind_of_bits(low((self.0 >> INDEX_BITS) & 0xf))
    }

    /// The tier of the node.
    pub fn tier(self) -> Tier {
        if self.0 >> (Raw::BITS - 1) == 0 {
            Tier::Frozen
        } else {
            Tier::Scratch
        }
    }

    /// The index of the node in the array of its kind.
    pub fn index(self) -> usize {
        let c = low((self.0 >> INDEX_BITS) & 0xf);
        let i = (self.0 & (MAX_INDEX - 1)) as usize;
        if c >= APP_CODE {
            i + (((c - APP_CODE + 1) as usize) << INDEX_BITS)
        } else {
            i
        }
    }
}

/// The largest number of nodes of the kind `k` in one tier: 7 times 2^27 for `App` and 2^27 for the other kinds (with the `wide` feature, 7 times 2^59 and 2^59). The last 2 `App` indices are not used, so that the handles `Raw::MAX` and `LAZY` are never the handle of a node.
pub fn max_index(k: Kind) -> usize {
    match k {
        Kind::App => (MAX_INDEX as usize) * (16 - APP_CODE as usize + 1) - 2,
        _ => MAX_INDEX as usize,
    }
}

/// The kind for the 4-bit code field. The codes 10 to 15 are blocks of `App`.
fn kind_of_bits(k: u32) -> Kind {
    match k {
        0 => Kind::BVar,
        1 => Kind::Sort,
        2 => Kind::Const,
        3 => Kind::App,
        4 => Kind::Lam,
        5 => Kind::Pi,
        6 => Kind::Let,
        7 => Kind::Lit,
        8 => Kind::Proj,
        9 => Kind::FVar,
        _ => Kind::App,
    }
}

/// The binder information of a `lam` or a `pi` node.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum BinderInfo {
    Default = 0,
    Implicit = 1,
    StrictImplicit = 2,
    InstImplicit = 3,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn handle_fields() {
        let e = ExprId::new(Tier::Scratch, Kind::Proj, MAX_INDEX - 1);
        assert_eq!(e.kind(), Kind::Proj);
        assert_eq!(e.tier(), Tier::Scratch);
        assert_eq!(e.index(), (MAX_INDEX - 1) as usize);
        let f = ExprId::new(Tier::Frozen, Kind::FVar, 0);
        assert_eq!(
            (f.kind(), f.tier(), f.index()),
            (Kind::FVar, Tier::Frozen, 0)
        );
    }

    #[test]
    fn app_uses_the_extra_codes() {
        let kinds = [
            Kind::BVar,
            Kind::Sort,
            Kind::Const,
            Kind::App,
            Kind::Lam,
            Kind::Pi,
            Kind::Let,
            Kind::Lit,
            Kind::Proj,
            Kind::FVar,
        ];
        for k in kinds {
            let top = (max_index(k) - 1) as Raw;
            for t in [Tier::Frozen, Tier::Scratch] {
                for i in [0, 1, MAX_INDEX - 1, top / 2, top] {
                    let e = ExprId::new(t, k, i);
                    assert_eq!((e.kind(), e.tier(), e.index()), (k, t, i as usize));
                }
            }
        }
        assert_eq!(max_index(Kind::App), 7 * MAX_INDEX as usize - 2);
        assert_eq!(LAZY.0, Raw::MAX - 1);
        assert_eq!(LAZY.index(), 7 * MAX_INDEX as usize - 2);
        assert_eq!(max_index(Kind::Pi), MAX_INDEX as usize);
        // The first node of the second block of `App` has the first extra code.
        let e = ExprId::new(Tier::Frozen, Kind::App, MAX_INDEX);
        assert_eq!(low(e.0 >> INDEX_BITS), APP_CODE);
    }

    #[test]
    fn the_index_field_fills_the_handle() {
        assert_eq!(INDEX_BITS + 5, Raw::BITS);
        #[cfg(feature = "wide")]
        {
            // An index above 2^32 keeps its high bits.
            let i: Raw = (1 << 40) + 3;
            let e = ExprId::new(Tier::Frozen, Kind::App, i);
            assert_eq!(
                (e.kind(), e.tier(), e.index()),
                (Kind::App, Tier::Frozen, i as usize)
            );
        }
    }
}
