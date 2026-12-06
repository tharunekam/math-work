# The exact minimum ordered density of the weighted Vega16 graph

Let G be the sixteen-vertex graph in @AmfixXx's reduction of @sanchan's Erdős 128 case. Let w be any nonnegative real vertex weights of total one, giving every independent set weight at most 2/5. In the ordered-edge convention of the registered statement,

    min Q(w) = 37/150.

The unique minimizing weight, in the original order of the eight core and then eight crown vertices, is

    (2,3,2,2,3,2,3,3,0,0,1,0,0,1,4,4) / 30.

This conclusion does not require the core to be heavy or the crown to be oriented. The minimizer has some independent sets of mass exactly 2/5. Thus every weight satisfying the registered strict independent-set hypotheses has Q(w)>37/150. The separate task of finding a half of ordered energy at most 1/25 remains necessary.

## Certificate

Put η=w₈+w₉+w₁₁+w₁₂. Use the first certificate if η≤1/4 and the second if η≥1/4. The original sixteen coordinate forms and the thirty forms 2·1−5·1_I, for the listed independent sets I, are nonnegative when evaluated at w. Add the form 1−4·1_{8,9,11,12} on the low side, and its negative on the high side. Its evaluation is nonnegative in the corresponding case. The other rows in each certificate are signed integer forms that only occur in squares.

For each of the 47 triples (a,b,t) in each case, t is a positive integer. Either both row evaluations are nonnegative or the two rows agree. The four supplied permutations preserve every edge and the distinguished four-set. Accordingly, after any permutation, the product of the two row evaluations is still nonnegative. With A denoting the adjacency matrix, form

    C_ij = D A_ij − Σ_(a,b,t) t Σ_p [h_a(p(i))h_b(p(j)) + h_b(p(i))h_a(p(j))].

On the low side, all 256 entries equal L, with 150L=37D. On the high side they are all at least 212450904 with D=800000000, giving a strict bound greater than 37/150. Every entry and both exact denominators are supplied in minimum-exact.json or reproduced by its reader from the integer forms. Multiplication by w_i w_j and summation proves the lower bound in both cases; the polynomial terms omitted from C have nonnegative evaluation.

For the displayed integer weight the total is 30, the ordered edge energy is 222 and the largest independent-set mass is 12, as can be verified over all 65,536 masks. Its normalized energy is exactly 37/150. Equality occurs only in the low case. All 84 permuted, positively weighted square terms in that case must then vanish. Their coefficient rows annihilate the displayed vector and have rank 15 by exact integer elimination. Their common nullspace is therefore its one-dimensional span, and normalization fixes the vector uniquely.

## Replay and status

Run `node check-exact.mjs` with minimum-exact.json in the same directory. The reader reconstructs the 41 edges directly from the registered defining formula, checks the four permutations and the independence of every mask used, and evaluates both sets of 256 entries with arbitrary-precision integers. It enumerates all independent sets to check the upper witness and computes the square-row rank by fraction-free elimination. There are no solver dependencies. The discovery calculation used linear optimization and square terms; the proof uses the stored integers only.

The earlier interval in MINIMUM.md is superseded by this exact result. The existing UniformDensity.lean candidate proves its weaker numerical bound using a different certificate. Exact numerical replay and a complete real proof are available for the sharp value here. A native Lean check of the sharp identity and rank is a separate obligation.
