//! The hash of the caches and of the value tables of engine V and of the memos of the checker (spec perf/19.19).
//!
//! A key of these tables is a few handles, and each lookup compares the full key. So the hash needs a good spread of the bits that select the slot, and it does not need the full mix of the store hash (spec 04.2.3), which uses two products for each word. One step is one product, as in the hash of `rustc` (FxHash). A slot that the high bits select reads the state directly. A table that the low bits select reads the state after `finish`, which folds the high bits into the low bits.

/// The odd constant of one step, the fraction part of the golden ratio.
const K: u32 = 0x9e37_79b9;

/// The constant of `finish`.
const KF: u32 = 0x85eb_ca6b;

/// The product of `a` and `b` modulo 2^32.
fn mul32(a: u32, b: u32) -> u32 {
    ((a as u64 * b as u64) & 0xffff_ffff) as u32
}

/// One step: mixes the word `k` into the state `h`. The high bits of the result depend on each bit of `h` and `k`.
/// `rotate_left` is outside the modelled functions.
#[allow(clippy::manual_rotate)]
pub(crate) fn mix(h: u32, k: u32) -> u32 {
    let r = (h << 5) | (h >> 27);
    mul32(r ^ k, K)
}

/// Mixes a handle into `h` in one step. With the `wide` feature of the store, the high 32 bits are folded into the low 32 bits. Without it, the high word is zero and the fold has no cost.
pub(crate) fn mix_raw(h: u32, x: rulean_store::Raw) -> u32 {
    let hi = (x >> 16) >> 16;
    mix(h, rulean_store::ids::low(x) ^ rulean_store::ids::low(hi))
}

/// The state with the high bits folded into the low bits, for a table that selects a slot by the low bits.
pub(crate) fn finish(h: u32) -> u32 {
    let x = mul32(h ^ (h >> 16), KF);
    x ^ (x >> 16)
}

/// The slot of the state `h` in a table of 2^`bits` slots, by the high bits.
pub(crate) fn top(h: u32, bits: u32) -> usize {
    (h >> (32 - bits)) as usize
}
