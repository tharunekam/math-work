## Checkpoint 8: independently reviewed complete family results

The active worker is **w14**, branch `research/math-fleet/w14`, run
`w14-cube-20261204t0602z`. The former cube-square branch is an archive/alias.
The authoritative claim is `research/math-fleet/workers/w14/STATE.json`.
The existing exact problem and issue57 were preserved during the atomic
numbered-branch migration; no other worker's lane was taken.

The following are complete ordinary auxiliary results with exact evidence.
They are not a full root solution, a Lean checker receipt, or an upstream merge.

1. **All cubic rational parameter changes of the moving (1,4,16) strip are
   excluded.** The complete trace bounds leave 736 tuples; a line argument
   removes 693, and 43 exact fibers close the rest. Root's independent
   polynomial-field census and differential series reproduce all 63 simple,
   six double and six triple contacts. See `w14_cubic_trace/all_cubic_1416.md`,
   `root/cubic-family-review.md`, and the two independent JSON receipts.
2. **No rational parameter change of any degree can supply a new column in
   that strip if even one cube value descends to the original base.** A
   rational radical has only two rational branch points; a small residue
   obstruction at 19 excludes every possible pair. See
   `highrank_after7/descending-cube-values.md` and `root/descending-cube-review.md`.
3. **Both signed-index-eight/nine strips have no rational-cover completion
   retaining two roots from the old base**, at any cover degree or height.
   Full generic groups and uniform ramification bounds leave 2716 signed
   indices. All 8148 residual derivatives were independently reproduced.
   See `global_after6/six_rational_radicals.md`.
4. **All three canonical elliptic seed families are closed for every rational
   constant gap.** For (-8,1,2), (9,1,-3), and (1,4,16), good-reduction inertia,
   160 independently checked Cartier certificates, and torsion-free local
   descent give complete selected pair groups over the elliptic parameter.
   The remaining cube-root condition is excluded at all eligible indices.
   See `w14_constructive/elliptic-seed.md` and
   `w14_free_rows/elliptic_seed_review.md`. Isolated fibers and further covers
   remain outside the theorem.
5. **Positive real trace uniqueness and a general rational content theorem**
   constrain mixed traces two and three. The latter treats every prime,
   including three. A separate exact search excludes its stated primitive
   seed pivot through 16000 with the other new roots unbounded. See
   `w14_free_rows/real_trace.md`, `denominators.md`, and
   `root/positive-trace-and-content-review.md`.
6. **Every nonconstant-difference arithmetic progression of multiplier maps
   on a fixed rational Fermat elliptic parameter curve, including rational
   translations, is excluded for the prescribed opposite trace three.**
   Real torsion collisions, monic specialization and complete Sturm/Galois
   certificates cover all integer indices. A second agent independently
   reconstructed discriminants and finite-field certificates. See
   `w14_free_rows/multiplier_sections.md`, `translated_sections.md`, and
   `w14_cubic_trace/audit_free/review.md`. The fixed-displacement case is not
   included in this checkpoint's claimed theorem.

**Residue-proof clarification.** A simple residual zero need not individually
Hensel-lift through numerator/denominator cancellation. The corrected proofs
use specialization of divisors, or the exact Kummer identity before Gauss
reduction. The finite certificates are unchanged. Read
`root/residue-branch-review.md` when using earlier radical receipts.

Work continues on independent numerical directions, broader geometric
families, and complete mixed-trace constraints. No full nine-positive-distinct
cube candidate has passed the exact root verifier. Later working files are
not part of this immutable manifest unless explicitly listed.


Manifest SHA-256: `fd313a6873fd90812f2a8925c3ee2d5e8b0a20500cd4190d5597bbb79d6de030`.
