# Independent root review of rational color erasure and generators

Reviewed on 2026-12-04 UTC. These are ordinary mathematical proofs, not Lean receipts and not solutions of the original unrestricted conjecture.

Frozen inputs:

- `../global_forcing/color_erasure.md`, SHA256 `74cb7bebaba193f93b9ec45943b1d1264bb0151ffad5e36c50788caf4388bcc9`.
- `../global_forcing/sublinear_generators.md`, SHA256 `a99d03311c5693bbc8d0f7f28687ca75b68302edf1e83e8dfa8777722d1ffd0f`.

The bisector count is for an apex and an unordered base pair. No three collinear permits at most two apices per base, including when an equilateral triangle contributes three different base/apex choices. Thus the stated sum of binomial degrees is at most n(n−1). Cauchy gives h²≤q(2(n−1)+h), and q≤(n−1)/100 indeed yields h<3(n−1)/20. The union bound over six edges of an ordered quadruple is valid without edge independence. Averaging over ordered triples gives a retained triangle with more than (n−3)/10 retained common neighbors. The stated lower bound on that neighborhood holds throughout n≥101.

Trilateration takes place in an affine frame with a nonsingular Gram matrix over the retained squared-distance field. Pairwise subtraction of the spoke equations is linear. When three unknown spoke values are equal, the same subtraction cancels them, so a circumcenter is recoverable without using the unknown value. General position guarantees the needed invertible coefficient matrix. Recovering two arbitrary endpoints uses at most six common-neighbor sites, eighteen spokes fixing those sites, six further retained spokes, and three frame lengths: twenty-seven values total. This is a formula for a fixed edge-color pattern, not reconstruction from an unlabeled multiset.

The disjoint-support iteration uses at most 1+27t erased values before its (t+1)st step. For t<ceil(k/27) this is at most k, including the endpoint cases k≡0 or1 modulo27. Every support excludes its target and all earlier supports. Erasing any k labels proves the stated field-generation and transcendence bounds.

For the separate n≥17 one-color result, a five-neighbor circle has a length-c graph contained in disjoint six-cycles, hence has an independent triple. Its squared circumradius is rational in the three side squares by the displayed Heron formula. Otherwise a chosen c-edge leaves at least nine sites with no c-edge to either endpoint. A K4-free graph on nine sites with no independent triple would have every degree exactly five: nonneighbors form a clique of size at most three, and neighbors have neither a triangle nor an independent triple, so there are at most five by R(3,3)=6. The odd degree sum is impossible. The resulting independent triple gives the stated nine-value formula.

For the generator theorem, support events are independent only conditional on the priority of their common target and only within that target's disjoint family. This is exactly what the proof uses; linearity of expectation over targets requires no further independence. Induction in strict priority order proves that the selected labels generate all the others. The integral recurrence, product, integer floor, and elementary exponential estimate are correct. The affine-coordinate field includes the Gram entries and equals the squared-distance field in both directions.

Verdict: both frozen statements pass this review. Neither bounds multiplicative rank or eliminates algebraic/rational palettes; neither closes the original half-distance problem.
