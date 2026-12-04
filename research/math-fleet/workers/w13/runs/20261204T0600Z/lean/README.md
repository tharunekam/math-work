# Shift adapter and finite divisor certificates

These files contain internal helpers for the full `Erdos647.erdos_647` target. They do not settle that target.

## Checked results

`ShiftAdapter.lean` proves, for every natural `n`,

```
Good n <-> forall k, 0 < k -> k <= n -> sigma 0 (n-k) <= k+2,
```

where `Good` is exactly the canonical supremum inequality over `Fin n`. The zero and endpoint cases are included. Its second theorem expresses failure by one strict shifted witness.

`ShiftCertificate.lean` includes the same adapter and proves a general finite certificate. If each element of a finite set `s` divides `m`, each is at most `B`, and `B^2 < m`, then `2 * s.card <= m.divisors.card`. The proof pairs every listed divisor `d` with `m/d`, proves pairing injectivity, and proves the two sets are disjoint. Thus a shift `k` with `k+2 < 2*s.card` certifies `not (Good n)` when `m=n-k`. A final pair of lemmas lifts divisibility from a residue class using only explicit congruence hypotheses.

These results do not assume that a finite residue cover exists. In fact, the separately reviewed boundary file explains an obstruction to fixed finite paired-divisor covers.

Both checked sources use Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, with both implicit-variable options disabled. Their receipts bind exact source digests and full compiler output. Every listed helper axiom audit contains only `propext`, `Classical.choice`, and `Quot.sound`.

## Exact canonical guard

`CanonicalShiftCertificate.lean` adds the exact pinned import `FormalConjectures.ErdosProblems.«647»` and the guard

```
(type_of% @Erdos647.erdos_647) <-> (exists n > 24, Good n)
```

proved by `Iff.rfl`, followed by the exact shifted version. This uses the upstream theorem's type, never its placeholder proof. Its exact canonical import and all nine named declarations were verified successfully in [hosted run 47282635380](https://github.com/tharunekam/math-work/actions/runs/47282635380) at research commit `4b0e4659ec0fd63460058f4edc40b15da64de3e4`. The helper check exited zero with empty stderr in 3.120811 seconds. All nine axiom reports contain only the standard three allowed axioms. Full receipts and raw streams are in `../hosted/`, and the independent evidence review is `../runtime/CANONICAL_HOSTED_REVIEW.md`. This verifies the internal helper/type bridge only; the full root problem and official upstream acceptance remain unproved/unobtained.

The pinned Formal Conjectures source is commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

## Runtime finding

The pinned compiler's legacy mode, selected by omitting `module`, loads private/server import metadata and caused severe paging. The research helpers now use the standard modern `module`, `public import`, and `@[expose] public section` form. This changes import visibility and compiler resource use, not the mathematical statements or kernel. The cached dependencies remain read-only in the isolated wrapper; all new build artifacts are private.
