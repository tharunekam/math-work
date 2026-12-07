# Order 46 at squared displacement 36

Let the distance-band permutation fix 0 and let its squared displacement be 36. There are 1,522,618,262,612 such permutations. For every one the permanent is strictly greater than the natural permanent. The numerical target for the signed-angular lower bound is 1.193503045604.

The calibrated natural scale bounds the true variance by 0.711643. The original primitive verification handles variance below 0.206741. The separately archived high-variance proof handles [0.64,0.711643]. Their immutable tree identities are in `dependencies.json`. The present comparison handles every point of the closed intervening interval, including all of its internal boundaries.

On each of 23 variance intervals the complete permutation energy graph supplies lower bounds for the raw and adjoint costs. To bound the adjoint cost on a joint variance and raw rectangle, subtract linear multiples of the two constraints from each edge, using the outward edge bound with the correct sign. Minimize the resulting additive edge cost on the original graph. Adding the lower endpoints of the two affine terms on the rectangle gives its stated adjoint lower bound. True variance and raw cost can therefore be used together in the signed-angular comparison. All coefficient minimizations and endpoint divisions are verified at integer precision.

The raw intervals start at the proved upper raw endpoint and descend without gaps. The first failing bin supplies an inclusive upper bound for the remaining raw region. For the other 193 bins the original signed-angular evaluation, with that bin's own upper raw endpoint, exceeds the target. The weakest successful result is 1.1935080. Each failed bin and all subsequent lower raw values are covered by the finite argument. In particular a successful signed evaluation is used only with the upper raw endpoint at which it was computed.

For this lower raw region we use necessary linear inequalities. Each is either a variance endpoint or a linear combination with a nonnegative raw coefficient. The backwards dynamic program computes the exact minimum remaining edge cost from each state. A prefix may be removed when its current cost plus that minimum strictly exceeds the cap of the linear form on the rectangle. Every feasible permutation survives this implication. The graph completes all 23 searches without truncation. A separate test matches every eligible word against a complete enumeration of the 10,038 first-label-6 permutations at four rational rectangles.

Across the 23 intervals, 246,374 depth-first prefix visits leave 20,156 paths. Three independently generated sets of original support planes have 131, 84 and 1 members. They eliminate 16,083 paths. The remaining 4,073 permutations are distinct. They are retained in deterministic graph order and tested at 192 further four-block Gibbs supports. For a support with rounded integer value `v`, the strict comparison is
\[
 256\,46^2 v>36\,10^9.
\]
Every new support has the original partition with quotas 10, 6, 7, 7, 6 and 10. The archive gives the complete ordered reference index list. The reference angles, four-block matrices and normalized costs all use the original order-46 sources.

## Reproduction

Run `node run.js` in this directory to recompute the 23 angular groups, the finite lists and every terminal support on the original matrix implementation. For a memory-bounded split, run `node run.js --prepare`, then invoke `node run.js --shard 0:16 shard00.json` and its eleven successive disjoint 16-reference intervals ending at 192. In increasing order pass the twelve output paths to `node run.js --join`. Each shard tests every remaining word against the assigned original supports. Their 4,073-bit coverage masks must have full union. The earlier low and high outer-range checkers retain their own normal commands.

The statement concerns a single squared displacement at order 46. The other energy sectors enter the all-order problem through their own certificates.
