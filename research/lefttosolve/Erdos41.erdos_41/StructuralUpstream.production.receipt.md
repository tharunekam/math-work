# Production structural adapter certificate

The unmodified branch source compiled with Lean 4.33.1, revision `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, against FormalConjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

- Source commit for `StructuralUpstream.lean`: `e9fb6f00415505378aea3cb6d80b1437a3a3a3fe`
- Git blob: `be57f719d44323e47a1e5ff653381ca7c96efea0`
- Source SHA-256: `63ecda79bcde4b1c64a17fb0fe8743f2478c12c1e794f01de41d079c73e01527`
- `PrefixTransplant.lean` SHA-256: `4fe97a6b1d75d460e05ec64b812683f1eba0820372bf4565f8ebd7f437ce2150`
- `SumsetCircuits.lean` SHA-256: `889dd0bd8c65909338359046af51499e68f6d60a42108608ffe31dfabf2a41cf`

Command executed from the verification checkout:

```sh
bash fc-check-alternate StructuralUpstream
```

The wrapper invoked the pinned Lean executable with `-j1 -o StructuralUpstream.olean StructuralUpstream.lean`. Its `LEAN_PATH` contained the local dependency objects, the pinned FormalConjectures library and the matching Mathlib package objects. The process exited with status 0 and printed:

```text
'Erdos41.circuit_bound_of_upstream' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.list_B3_iff_upstream' depends on axioms: [propext, Quot.sound]
```

This certificate records the two upstream-typed structural lemmas. The unrestricted Erdős 41 density assertion remains open.
