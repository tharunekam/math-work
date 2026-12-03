# A303543 H1: independent source review

**Pass: all 299 witness equations, positive-index conditions, and two helper derivations are valid at source level. Kernel compilation remains pending in the separately audited CI run.**

This review reads the actual Lean file and independently computes the Catalan sequence. It does not read the author's generator or witness data.

## Exact proof and target

- File: `proofs/oeis-a303543.R1.H1.lean`, 21,594 UTF-8 bytes.
- SHA-256: `d7ba19286c061a51e5ef22f2a5d39023e72de7ec9dd1810bfadb2e23435dead5`.
- Git blob: `8cc64ba264829e65469624e8b5dd7094ba849a9f`.
- Declaration: root-level `theorem OMA.solution : OMA.R_oeis_a303543_R1.H1`.
- PR33 head: `bc6e24c9da95c40cd1653fab57a2726c878b015e`.
- Validation base: `9b070864d45f608dd5f3a25c4c9df7e217fbebbe`.
- CI merge: `e9a87cd67e4074576da355fd6156c66d70654c25`.

The proof fetched at that CI merge is byte-identical to the locally reviewed file. The statement and reduction retain their earlier reviewed blobs, respectively `404f30346a3034207b9e91ee8c0615b72e4daaae` and `377e404bf71b6534defb898e76533f9f99d77e8c`.

The exact target quantifies over natural numbers `n <= 300` and, under `1 < n`, requires natural witnesses `a,b,k,m` with both `0 < k` and `0 < m`, and `a^2 + b^2 + catalan k + catalan m = n`.

## Complete finite coverage

The parser accounts for every noncomment line, accepts precisely the expected two imports and three declarations, and finds exactly 301 branches after `intro n hn; interval_cases n`.

Branches 0 and 1 introduce the impossible hypothesis `1 < n` and use `omega`. Every subsequent branch contains one literal tuple and `norm_num` with exactly the Catalan lemmas required by its two indices. All 299 equations for `n=2..300` pass an independent integer check. All indices are positive. The optional OEIS counting conventions `a <= b` and `k <= m` also happen to hold for every tuple, although the repository existence statement does not require ordering.

The independent computation uses `C(0)=1` and `C(t+1)=sum(C(i)*C(t-i), i=0..t)`, yielding `[1,1,2,5,14,42]`. It does not use binomial coefficients. The largest square bases are 12 and 17; the largest indices are 4 and 5. Eighteen witnesses contain a zero square, which the source permits. The last witness is `300 = 3^2 + 17^2 + C(1) + C(1)`.

## Pinned helper lemmas

Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` is independently bound by the `mathlib` entry of formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`'s `lake-manifest.json` (blob `fae5d498d3f9dc3f6d1efd7c2adc03dd5bb6c8d6`, input revision `v4.33.1`).

Three exact Mathlib files were downloaded and their Git blobs recomputed:

| File | Git blob |
| --- | --- |
| `Mathlib/Combinatorics/Enumerative/Catalan/Basic.lean` | `ec45a1f5c210e6fa033b69d998729f96f0b4d43f` |
| `Mathlib/Data/Nat/Choose/Central.lean` | `152abd2a21a3c1dbb07ede1148565dba31ada5cf` |
| `Mathlib/Data/Nat/Choose/Basic.lean` | `1cd090d71c8175e5f2071d939d30394b4c56d9de` |

The public theorem has the exact type `catalan n = n.centralBinom / (n + 1)`. The global lemmas `catalan_one`, `catalan_two`, and `catalan_three` have the expected values. The definition of `centralBinom n` is `(2*n).choose n`; `Nat.choose` has the usual Pascal recursion. These public definitions are explicitly exposed in the pinned module sources.

Each private helper applies transitivity to the public formula and then `decide +kernel` to a closed natural-number equality. An independent Pascal-recursion check gives `choose 8 4 = 70`, `70 / 5 = 14`, `choose 10 5 = 252`, and `252 / 6 = 42`, with zero division remainders. This verifies the two helper derivations at source level. Actual elaboration and the final axiom dependencies remain for the unchanged CI checker.

## Proof discipline and scope

The submitted source adds exactly two private helper theorems and `OMA.solution`. It does not invoke the admitted statement `main` or the reduction's `main`, and contains no admission, new axiom, native evaluation, custom tactic, or trust-changing option. Both helper values are used: C4 in ten branches and C5 in branches 226 and 286.

This is a finite proof of H1 through 300. It establishes neither H2 for `n > 300` nor the unrestricted parent conjecture. No remote mutations were made by this reviewer.

Machine-readable review: `REVIEW.json`, SHA-256 `4aafeb2c8783e045fa223b5ffd0c1739af90ddbe0cd3fa3d48a9447fd907e441`. Independent parsed tuples are preserved in `independent_witnesses.json` and the exact reviewed source in `proof.lean`.
