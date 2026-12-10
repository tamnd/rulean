//! The open-addressing table of spec 04.2.4 and 10.6.
//!
//! A table maps a 32-bit hash to one or more values of the handle type `Raw` (`u32`, or `u64` with the `wide` feature). It does not know the keys. The caller walks the probe sequence with `start`, `get` and `next`, compares its own key at each value with the same hash, and calls `put` at the free position where the walk stopped. So the table has no closure and no trait, and a lookup never trusts a hash alone (spec 04.2.3).
//!
//! A table can carry an epoch for each slot. Then `clear` is O(1): it moves to the next epoch, and every slot of an older epoch counts as free (spec 04.8). The frozen tier has no epochs.
//!
//! A typical lookup:
//!
//! ```
//! # use rulean_store::table::{Table, Probe};
//! # let mut t = Table::new(false);
//! # let keys: Vec<u64> = vec![7];
//! # let key = 7u64;
//! # let hash = 7u32;
//! # t.put_new(hash, 0);
//! let mut pos = t.start(hash);
//! let mut found = None;
//! let mut walking = true;
//! while walking {
//!     match t.get(pos) {
//!         Probe::Free => walking = false,
//!         Probe::Full(h, v) => {
//!             if h == hash && keys[v as usize] == key {
//!                 found = Some(v);
//!                 walking = false;
//!             } else {
//!                 pos = t.next(pos);
//!             }
//!         }
//!     }
//! }
//! assert_eq!(found, Some(0));
//! ```

use alloc::vec::Vec;

use crate::ids::Raw;

/// The state of one slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Probe {
    /// The slot is free. A walk stops here.
    Free,
    /// The slot holds a value with this hash.
    Full(u32, Raw),
}

/// A slot of a table without epochs. The hash and the value are in one record, so one step of a walk reads one cache line.
#[derive(Clone, Copy, Debug)]
struct Slot {
    hash: u32,
    value: Raw,
}

/// A slot of a table with epochs.
#[derive(Clone, Copy, Debug)]
struct EpochSlot {
    epoch: u32,
    hash: u32,
    value: Raw,
}

/// An open-addressing table from 32-bit hashes to values of the handle type `Raw`, with linear probing.
#[derive(Clone, Debug)]
pub struct Table {
    /// The slots if the table has no epochs, or no slots.
    slots: Vec<Slot>,
    /// The slots if the table has epochs, or no slots.
    eslots: Vec<EpochSlot>,
    use_epochs: bool,
    epoch: u32,
    count: usize,
    mask: usize,
    /// True if the table takes a higher load before it grows, because a doubling would put the store over its budget (see `set_dense`).
    dense: bool,
    /// True if the table can take a load of up to 3/4 before it grows, and false for a load of up to 1/2 (see `set_wide`).
    wide: bool,
    /// The largest count of values that the table holds before it grows. The modes and the capacity set it, so a new value costs one compare (see `grows_with`).
    limit: usize,
}

/// The first capacity of a table. It is a power of two.
const FIRST_CAPACITY: usize = 16;

/// A value that marks a free slot in a table without epochs.
const FREE: Raw = Raw::MAX;

impl Table {
    /// A new empty table. With `use_epochs`, `clear` is O(1).
    pub fn new(use_epochs: bool) -> Table {
        Table::with_capacity(FIRST_CAPACITY, use_epochs)
    }

    /// A new empty table with room for at least `n` slots. The capacity is a power of two.
    pub fn with_capacity(n: usize, use_epochs: bool) -> Table {
        let cap = Table::capacity_for(n);
        // `vec!` with a copied slot is one loop of plain stores, which the compiler makes wide. A loop of `push` tests the capacity at each slot. This fill is most of the cost of a growth (spec perf/19.39).
        let slots = if use_epochs {
            Vec::new()
        } else {
            alloc::vec![
                Slot {
                    hash: 0,
                    value: FREE,
                };
                cap
            ]
        };
        let eslots = if use_epochs {
            alloc::vec![
                EpochSlot {
                    epoch: 0,
                    hash: 0,
                    value: FREE,
                };
                cap
            ]
        } else {
            Vec::new()
        };
        Table {
            slots,
            eslots,
            use_epochs,
            // The slots start in epoch 0, so the live epoch is 1 and every slot is free.
            epoch: 1,
            count: 0,
            mask: cap - 1,
            dense: false,
            wide: false,
            limit: cap / 2,
        }
    }

    /// The capacity of `Table::with_capacity(n, _)`: the smallest power of two that is at least `n` and at least the first capacity.
    pub fn capacity_for(n: usize) -> usize {
        let mut cap = FIRST_CAPACITY;
        while cap < n {
            cap *= 2;
        }
        cap
    }

    /// The number of bytes of the slots of `Table::with_capacity(n, use_epochs)`, with no allocation.
    pub fn bytes_for(n: usize, use_epochs: bool) -> usize {
        let per_slot = if use_epochs {
            core::mem::size_of::<EpochSlot>()
        } else {
            core::mem::size_of::<Slot>()
        };
        Table::capacity_for(n) * per_slot
    }

    /// The number of values in the table.
    pub fn len(&self) -> usize {
        self.count
    }

    /// True if the table has no value.
    pub fn is_empty(&self) -> bool {
        self.count == 0
    }

    /// True if the table takes a higher load before it grows, because of the budget (see `set_dense`).
    pub fn is_dense(&self) -> bool {
        self.dense
    }

    /// Lets the table take a higher load before it grows: 3/4 in place of 1/2, or 7/8 in place of 3/4 for a wide table. A walk is then longer, but the table does not double. The store uses this mode when the doubling would put it over its budget (spec perf/17.6).
    pub fn set_dense(&mut self) {
        self.dense = true;
        self.set_limit();
    }

    /// True if the table takes a load of up to 3/4 before it grows (see `set_wide`).
    pub fn is_wide(&self) -> bool {
        self.wide
    }

    /// Lets the table take a load of up to 3/4 before it grows, in place of 1/2. The table keeps this mode when it grows. The store uses it for the frozen expressions, where a doubling of a large table holds the old and the new slots at the same time (spec perf/20.5.2).
    pub fn set_wide(&mut self) {
        self.wide = true;
        self.set_limit();
    }

    /// Sets `limit` from the capacity and the modes. The capacity is a power of two and at least `FIRST_CAPACITY`, so each fraction is exact.
    fn set_limit(&mut self) {
        let cap = self.capacity();
        self.limit = if self.dense && self.wide {
            cap - cap / 8
        } else if self.dense || self.wide {
            cap - cap / 4
        } else {
            cap / 2
        };
    }

    /// True if a table with `n` values must grow: the load is above 1/2, above 3/4 in the dense or the wide mode, or above 7/8 in the two modes.
    pub fn grows_with(&self, n: usize) -> bool {
        n > self.limit
    }

    /// True if `n` values are a load above 1/2 and `n - 1` values are not. A store that has a budget looks at the budget at this value also for a wide table, so the nodes before the growth at 3/4 also count against the budget (see `set_dense`). This is true for one value of `n` only, so the store does not measure its memory at each new node.
    pub fn crosses_half(&self, n: usize) -> bool {
        n == self.capacity() / 2 + 1
    }

    /// The number of slots.
    pub fn capacity(&self) -> usize {
        self.mask + 1
    }

    /// The number of bytes of the slots.
    pub fn bytes(&self) -> usize {
        Table::bytes_for(self.capacity(), self.use_epochs)
    }

    /// The first position of the probe sequence for `hash`.
    pub fn start(&self, hash: u32) -> usize {
        (hash as usize) & self.mask
    }

    /// The position after `pos` in the probe sequence.
    pub fn next(&self, pos: usize) -> usize {
        (pos + 1) & self.mask
    }

    /// The state of the slot at `pos`.
    pub fn get(&self, pos: usize) -> Probe {
        if self.use_epochs {
            let s = self.eslots[pos];
            if s.epoch == self.epoch {
                Probe::Full(s.hash, s.value)
            } else {
                Probe::Free
            }
        } else {
            let s = self.slots[pos];
            if s.value != FREE {
                Probe::Full(s.hash, s.value)
            } else {
                Probe::Free
            }
        }
    }

    /// True if the table has epochs.
    pub fn has_epochs(&self) -> bool {
        self.use_epochs
    }

    /// The hash and the value of the slot at `pos` in a table without epochs. The value of a free slot is `Raw::MAX`. The caller makes sure that the table has no epochs.
    #[inline(always)]
    pub fn plain_slot(&self, pos: usize) -> (u32, Raw) {
        let s = self.slots[pos];
        (s.hash, s.value)
    }

    /// `put` for a table without epochs, when the caller knows that the new count does not make the table grow (spec perf/05.10). So it does not look at the epochs and the limit.
    #[inline(always)]
    pub fn put_plain(&mut self, pos: usize, hash: u32, value: Raw) {
        self.slots[pos] = Slot { hash, value };
        self.count += 1;
    }

    /// Puts `value` with `hash` in the free slot at `pos`, which is the slot where a walk for `hash` stopped. The table can grow, so the position is not valid after the call.
    pub fn put(&mut self, pos: usize, hash: u32, value: Raw) {
        if self.use_epochs {
            self.eslots[pos] = EpochSlot {
                epoch: self.epoch,
                hash,
                value,
            };
        } else {
            self.slots[pos] = Slot { hash, value };
        }
        self.count += 1;
        // The load stays at most `limit`, which is at most 7/8 of the slots, so a walk always reaches a free slot.
        if self.grows_with(self.count) {
            self.grow();
        }
    }

    /// Puts `value` with `hash` in the table without a lookup. The caller knows that no equal key is in the table.
    pub fn put_new(&mut self, hash: u32, value: Raw) {
        let mut pos = self.start(hash);
        while self.get(pos) != Probe::Free {
            pos = self.next(pos);
        }
        self.put(pos, hash, value);
    }

    /// Makes the table empty. With epochs this is O(1). Without epochs it writes each slot.
    pub fn clear(&mut self) {
        if self.use_epochs && self.epoch < u32::MAX {
            self.epoch += 1;
        } else {
            let mut i = 0;
            while i < self.capacity() {
                if self.use_epochs {
                    self.eslots[i].epoch = 0;
                } else {
                    self.slots[i].value = FREE;
                }
                i += 1;
            }
            self.epoch = 1;
        }
        self.count = 0;
    }

    /// Doubles the capacity and puts each value again. The new table is not dense, and it keeps the wide mode.
    fn grow(&mut self) {
        let wide = self.wide;
        let old = core::mem::replace(
            self,
            Table::with_capacity(self.capacity() * 2, self.use_epochs),
        );
        self.wide = wide;
        self.set_limit();
        let mut i = 0;
        if self.use_epochs {
            while i < old.capacity() {
                if let Probe::Full(h, v) = old.get(i) {
                    self.put_new(h, v);
                }
                i += 1;
            }
        } else {
            // The new table has two times the slots and the same values. The old load was at most 7/8, so the count is below the limit of the new table, and no put makes it grow again. The walk reads the plain slots and does not test the limit.
            while i < old.slots.len() {
                let s = old.slots[i];
                if s.value != FREE {
                    let mut pos = self.start(s.hash);
                    while self.slots[pos].value != FREE {
                        pos = self.next(pos);
                    }
                    self.slots[pos] = s;
                    self.count += 1;
                }
                i += 1;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn find(t: &Table, keys: &[u64], key: u64, hash: u32) -> (Option<Raw>, usize) {
        let mut pos = t.start(hash);
        loop {
            match t.get(pos) {
                Probe::Free => return (None, pos),
                Probe::Full(h, v) if h == hash && keys[v as usize] == key => return (Some(v), pos),
                Probe::Full(..) => pos = t.next(pos),
            }
        }
    }

    #[test]
    fn insert_find_and_grow() {
        for epochs in [false, true] {
            let mut t = Table::new(epochs);
            let mut keys = Vec::new();
            // A bad hash: many keys share a hash, so the walk must compare the keys.
            for k in 0..1000u64 {
                let hash = (k % 7) as u32;
                let (found, pos) = find(&t, &keys, k, hash);
                assert_eq!(found, None);
                keys.push(k);
                t.put(pos, hash, (keys.len() - 1) as Raw);
            }
            assert_eq!(t.len(), 1000);
            assert!(t.capacity() >= 2000);
            for k in 0..1000u64 {
                assert_eq!(find(&t, &keys, k, (k % 7) as u32).0, Some(k as Raw));
            }
            t.clear();
            assert!(t.is_empty());
            assert_eq!(find(&t, &keys, 3, 3).0, None);
            t.put_new(3, 3);
            assert_eq!(find(&t, &keys, 3, 3).0, Some(3));
        }
    }

    #[test]
    fn dense_table_grows_at_three_quarters() {
        let mut t = Table::with_capacity(64, false);
        t.set_dense();
        let mut keys = Vec::new();
        for k in 0..48u64 {
            let hash = (k * 2654435761) as u32;
            let (found, pos) = find(&t, &keys, k, hash);
            assert_eq!(found, None);
            keys.push(k);
            t.put(pos, hash, (keys.len() - 1) as Raw);
        }
        // 48 values of 64 slots is a load of 3/4, so the table did not grow.
        assert_eq!(t.capacity(), 64);
        assert!(t.grows_with(49));
        let (_, pos) = find(&t, &keys, 48, 7);
        keys.push(48);
        t.put(pos, 7, 48);
        assert_eq!(t.capacity(), 128);
        assert!(!t.is_dense());
        for k in 0..48u64 {
            assert_eq!(
                find(&t, &keys, k, (k * 2654435761) as u32).0,
                Some(k as Raw)
            );
        }
        assert_eq!(find(&t, &keys, 48, 7).0, Some(48));
    }

    #[test]
    fn wide_table_grows_at_three_quarters_and_stays_wide() {
        let mut t = Table::with_capacity(64, false);
        t.set_wide();
        let mut keys = Vec::new();
        for k in 0..48u64 {
            let hash = (k * 2654435761) as u32;
            let (_, pos) = find(&t, &keys, k, hash);
            keys.push(k);
            t.put(pos, hash, k as Raw);
        }
        // 48 values of 64 slots is a load of 3/4, so the table did not grow.
        assert_eq!(t.capacity(), 64);
        let (_, pos) = find(&t, &keys, 48, 7);
        keys.push(48);
        t.put(pos, 7, 48);
        assert_eq!(t.capacity(), 128);
        assert!(t.is_wide());
        // The wide mode stays after the growth, and the dense mode adds a load of up to 7/8.
        assert!(!t.grows_with(96));
        assert!(t.grows_with(97));
        t.set_dense();
        assert!(!t.grows_with(112));
        assert!(t.grows_with(113));
        for k in 0..48u64 {
            assert_eq!(
                find(&t, &keys, k, (k * 2654435761) as u32).0,
                Some(k as Raw)
            );
        }
        assert_eq!(find(&t, &keys, 48, 7).0, Some(48));
        // 128 slots: the value 65 crosses the load of 1/2, and the values 64 and 66 do not.
        assert!(!t.crosses_half(64));
        assert!(t.crosses_half(65));
        assert!(!t.crosses_half(66));
    }
}
