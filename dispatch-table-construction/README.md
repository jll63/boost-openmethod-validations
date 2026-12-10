# Dispatch table construction

`dispatch.qnt` models `initialize()` in
`include/boost/openmethod/initialize.hpp` as of boostorg/openmethod `236495d`,
step by step:

- `augment_classes`: the transitive closure of the bases the class records
  declare, direct bases by sort-and-mark, and the cones (`transitive_derived`).
- `assign_slots`: the tree pass, then the lattice pass in cone-size order,
  with `pick_slot`'s cost sweep.
- `build_dispatch_tables`: groups keyed by applicability masks, strides, the
  cell table, `select_dominant_overriders` and `next`.

`init` draws a random program - up to 6 classes (bases have lower ids than
derived classes), up to 3 methods of arity up to 3, up to 4 overriders each -
and everything else is a pure function of it.

## Invariants

| Invariant | Checks |
|---|---|
| `hierarchyOk` | the closure, direct bases and cones match the real hierarchy |
| `slotsOk` | every slot a class needs is in its v-table, and no two collide |
| `pickSlotOk` | `pick_slot`'s sweep finds the cheapest free slot |
| `cellIndicesOk` | the cell indices are 0 .. cells-1, each once |
| `dispatchOk` | v-tables + groups + strides give the cell the arguments' own candidate set gives |
| `selectionOk` | pairwise elimination finds the best viable overrider (one more specific than all others) |
| `nextConsistent` | every cell an overrider wins computes the same `next` for it |

`coreInvariants` is all but `nextConsistent`; `allInvariants` is all.

## Running

```bash
quint run dispatch.qnt --max-steps=1 --max-samples=100000 \
    --invariant=coreInvariants --backend=rust
```

100,000 samples take about 2.5 minutes. `quint verify` (Apalache) is not
practical on this model: it folds over powersets and nested lists.

To check that the invariants can fail, each was broken in a mutant of the
model (`pick_slot` ignoring occupied slots, a wrong stride, a looser
`is_more_specific`); `slotsOk`, `dispatchOk` and `selectionOk` caught them
within 3,000 samples.

## Findings on 236495d

Both were confirmed in C++ against the library.

1. **`next` depends on the cell** (`nextConsistent`, first sample). With
   `B` and `C` deriving virtually from `A`, `D` from `B` and `C`, `Y` from `X`,
   and the overriders `f(A, X)`, `f(B, Y)` and `f(C, X)`, `f(B, Y)` wins
   `(B, Y)` and `(D, Y)`, whose `next` are `f(A, X)` and `f(C, X)`. It is
   stored per overrider, so one of the two is wrong: `f(b, y)` called
   `f(C, X)` with a `B` and threw `std::bad_cast`.
2. **Selection depends on registration order** (`selectionOk`, at 100,000
   samples). `is_more_specific` ignores the positions where the classes are
   unrelated, as C++ overload resolution does, so it is not transitive. With
   `E` deriving from `B` and `D`, `D` from `C`, and `p (B, E, B)`,
   `q (D, B, B)`, `r (B, E, A)`, `s (C, E, E)` called with `(E, E, E)`: in
   the order p, q, r, s the library picked `s`; with `s` first it reported an
   ambiguity. Clang rejects the same overload set as ambiguous (GCC picks `s`).

Both are fixed on the branch `fix/overrider-selection` of the library, which
keeps the C++ rule: an overrider is selected only if it is more specific than
every other candidate, and `next` is computed per cell. The model still
describes the code before the fix.
