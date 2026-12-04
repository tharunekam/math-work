## Checkpoint 9: full weighted groups and broader family constraints

The canonical worker remains **w14**, branch `research/math-fleet/w14`, run
`w14-cube-20261204t0602z`, issue57. No other lane or problem was taken.
The full nine-cube target is **UNSOLVED**. These are ordinary auxiliary
results and exact bounded calculations, not an official root Lean proof.

1. **Both shared weighted fibers now have independently checked full rank-four
   groups.** For the strip (81,145,300)/(456,460,495), a fourth generator comes
   from a dual quartic; exact independence and exhaustive saturation through
   179 prove the full free basis. A separate agent checked all 41 prime indices
   with 165 finite-field character rows and reproduced the 124,454,421-vector
   cube sieve independently. Only the pivot and two old columns survive.
   See `w14_constructive/weighted-fourth.md` and
   `w14_cubic_trace/after10/weighted_review.md`.
2. **The other shared weighted fiber's missing generator was recovered on a
   degree-nine covering.** For the strip
   (3735,6399,11455)/(35970,36024,36340), the exact Eisenstein triple lifts to
   an independent fourth point. The independently repeated saturation bound
   is 258, index one. Its complete descent coset has no new column within
   the stated 227,057,191 coefficient vectors. See `w14_fiber0/fiber0.md`,
   exact coordinates, covering certificate, and `audit_shared_zero*`.
3. **Variable pivots were tested across both complete descent-coset types.**
   The first fiber used 131,609,088 ordered pivot-partner checks; the second
   used 394,692,608. No pivot had three matching partners. Exact two-partner
   matches reproduce only the known strips. These are finite coefficient
   ranges on these two fibers. Separately, the common-radical curve for
   three distinct nontorsion fixed offsets has genus 55 (37 in the specified
   opposite-flex exception). See `w14_constructive/variable-pivots.md`.
4. **The visible-plane quartic construction for moving (1,4,16) is excluded.**
   The complete finite plane classification has 122 supports, with six fully
   supported residual quartics. Independent exact discriminant identities
   and squarefree reductions give at least 6120 odd branch places and genus
   at least 3057 for each geometrically irreducible quartic. This concerns
   precisely the plane sections described in the proof, not all quartic
   reparametrizations. See `w14_cubic_trace/next/quartic_residual_planes.md`
   and `root/quartic-plane-review.md` with two independent audit scripts.
5. **Both axes of the prescribed mixed traces two and three require at least
   five geometric branch places in a nonconstant rational family.** All
   constant-gap genus-zero/one families, including fixed displacement and
   the opposite axis, are excluded. A sharper differential and real-image
   argument gives 2r1+r2 >= 9. At five branches only (4,1) survives; at six,
   (0,6) does not. These statements do not constrain isolated numerical
   grids. See `w14_free_rows/fixed_displacement.md`, `opposite_axis.md`,
   `w14_cubic_trace/after9/saturated_ramification.md`, and the independent
   reviews in `after9/addendum_review.md` and `root/small-branch-review.md`.
6. **Equal cube-class rectangles have a local index constraint at every
   prime at least five.** The doubled-index case reduces to cube class 7
   with a rank-one elliptic quotient of a remaining genus-two equation;
   that residual case is not declared closed. See
   `w14_constructive/equal-class-indices.md` and the independent
   `w14_fiber0/equal_class_review.md`.

Current new work attacks rational shifts in a newly constructed rank-two
Picard family and independent weighted constructions. These later working
files are not included as verified results in this checkpoint.

**Publication distinction.** The previous whole MO485909 proof remains on
its separate signed publication lane; at 06:42 UTC its receipts were queued
and no canonical proof file was present. No duplicate filing was made.

**External action distinction.** An attempted detailed checkpoint8 public
desk note was rejected by automatic approval review. It was not posted;
the proposed text is preserved only as such. See the blocked receipt.
The existing desk lease heartbeat succeeds, and the GitHub claim persists.


Manifest SHA-256: `4dd28862ab6748ba6db542d26d869b33309c205d1b262c37504ca3d2e4506bd8`.
