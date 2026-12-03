# Independent review: A343384 finite certificate

**PASS: exact-source, exact-byte, and independent integer-arithmetic review.**
This review does not claim Lean compilation. The normal pinned repository
checker and its axiom report remain the authoritative compilation evidence.

## Frozen inputs

- Proof: `oeis-a343384.R1.H1.lean`, 42044 bytes.
- Proof SHA256: `9aa80a932d71d1d2bbad1a8d5a1fac87f4ea4a3dd8fdf1e0c2c808d299ea670f`.
- Source main: `127ba4d24a4e46b35eb664a7ee10a3d6579cf554`.
- Reduction blob: `28c72240a42b12157495b8f103004a9f136aa21d`.
- Reduction SHA256: `ef1492dde6b975c805a5b528d2be8ee0fc6861a1ec2c49d5cf29bf5c81220094`.
- Witness JSON SHA256: `abd7470c50e73723d92cc8caab09ab1a5b40f4d5b673a9601e1be4afa8d6e4b3`.

## Exact target and arithmetic

The theorem has exactly the existing type `OMA.R_oeis_a343384_R1.H1`.
Its statement quantifies over every natural number `n <= 1000`, and requires
strictly positive natural witnesses `a,b,c,d` satisfying

`a^3 / 3 + b^3 / 4 + c^3 / 5 + d^6 / 6 = n`.

Every division is natural-number division. The independent script parses the
actual 1001 tuple lines from the Lean file in their source order and recomputes
the four integer floors, using multiplication for the cubes and sixth power.
Every identity passes for its exact row number `n = 0,...,1000`; all 4004
coordinates are strictly positive. The separate witness JSON agrees with
every parsed row but is not used as the arithmetic source.

The zero endpoint is preserved: `(1,1,1,1)` yields the four floors
`0,0,0,0`. The last tuple is `(1, 10, 7, 4)` and gives the floors
`[0, 250, 68, 682]`, whose sum is 1000. Coordinate maxima are
`[8, 15, 17, 4]`. There are no skipped, duplicated, or extra
case lines relative to the `interval_cases n` range.

## Source and proof review

The proof imports exactly its existing reduction, declares one solution
theorem, introduces the original upper bound, and uses `interval_cases n`
followed by explicit witnesses and ordinary `norm_num`. It adds no assumptions
and does not invoke the open root theorem or the unbounded H2 obligation.
No `sorry`, `admit`, axiom declaration, `unsafe`, or `native_decide` occurs in
the Lean code after comments are removed. The static target remains unchanged.

This closes only the finite catalog step if the checker accepts the proof;
it does not prove the unbounded representation conjecture. The review script
and JSON preserve the exact independent check for every row.
