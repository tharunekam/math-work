# Mixed-label local rank pools and the rectangle obstruction

W121 generation 26, Erdős 165. Auxiliary deterministic result. No claim of an asymptotic equivalent, new Ramsey coefficient, or literature priority.

## A mixed-label extension with a deletion penalty

Use the cross-augmented split F_c of a triangle-free graph H, split set X, and exterior puncture Y. Let a=alpha(H), and suppose d(t) is a lower bound on deletions lowering rank by at least t. Let Z contain Y, and let D be an independent set in F_c-Y supported on base vertices in Z whose base neighborhoods are also contained in Z. D may have both split labels. For i in {0,1}, put

    B_i = {v in X-Z : some p in D is adjacent in F_c to (v,i)}.

If |D|>r, r<a, and |Z union B_i|<d(r+1) for either i, then alpha(F_c-Y)>a.

Proof: deletion comparison supplies an independent base set J in H-(Z union B_i) of size at least a-r. Lift every exterior member of J unchanged and every member of J intersect X with common label i. The lift is independent: its exterior adjacencies would project to H[J], and its split copies have the same label. There is no edge to D from an exterior member of J, because all base neighbors of D's support lie in Z. There is no edge to D from a split member of J by exclusion of B_i (or, for an exterior member of D, by the base neighborhood condition). D and this lift are disjoint, so their union has more than a vertices. This gives the necessary inequality

    |Z| + min(|B_0|,|B_1|) >= d(r+1)

for every such local improvement in a safe split. In particular if X is contained in Z, every mixed-label local improvement extends, with no additional deletion cost. This is stronger than the uniform-layer extension; no assumption on the rank of the original pool is necessary if r is an available deletion threshold.

## A C4 obstruction not detected by any uniform capacity cut

Let x,y in X and u,v outside X union Y form a complete bipartite rectangle (four distinct vertices; X independent and H triangle-free). Let K={x,y,u,v}. For EVERY edgewise signing the copies above K contain an independent triple:

* If a row of the two-by-two sign matrix is constant, take the opposite copy of that row vertex and both exterior vertices u,v. They are nonadjacent by triangle-freeness.
* If a column is constant, take both split copies with its opposite common label and that column vertex.
* Otherwise both rows and both columns are nonconstant. The matrix alternates. Take u and the two split copies opposite the signs at u. These copies have different labels but share exterior neighbor v, with precisely those labels at v. The augmentation rule therefore does not join them.

This argument remains valid in the full graph, including any further exterior witnesses; it does not assert that the induced copies of an arbitrary pool equal the augmentation of the induced base graph. In particular if a>2 and

    |N_H[K] union Y union X| < d(3),

no signed augmented split is safe. More precisely take Z=N_H[K] union Y; if the matrix is constant in a row or column the earlier uniform extension suffices without X. For the alternating case apply the mixed extension with the two possible exterior choices and both uniform labels of J, using the smallest of the four penalty sets. Thus local uniform matching feasibility cannot replace mixed-label safety even for a genuine low-cost deletion-rank lock.

## Strict finite example

On vertices 0,...,10 take edges

    03 04 07 15 16 17 18 25 26 27 28 35 39 46 4,10
    5,10 69 7,10 89 9,10.

The graph is triangle-free, has a=4, and actual deletion costs (0,3,6,9,11). Put X={1,2}, Y=empty and Q={6,8}. Their induced rectangle K=X union Q has closed neighborhood {1,2,4,5,6,7,8,9}, of size eight, less than d(3)=9. Its antineighborhood {0,3,10} has rank two. The mixed theorem therefore gives rank at least five for every signing.

The independent finite audit uses explicit independent-subset containment to compute every induced rank and exact deletion cost, then tests EVERY P subset X and independent Q' subset V-X with rank r<a and |N[P union Q']|<d(r+1). All 134 locked uniform pools satisfy all capacity cuts (1375 cuts, 50 positive-deficit pools). Therefore not even the full family of preceding local uniform capacity tests detects this obstruction. Enumerating all 256 edgewise signings and explicitly checking independent subsets of the augmented graph gives rank 5 in 142 cases and 6 in 114. Two signings even preserve rank in both global uniform layers, but neither is safe for the full augmentation.

The finite computations establish these exact finite-example facts, not an asymptotic statement. The graph is not rank-extremal. The mixed extension and rectangle argument above are mathematical proofs; the companion Lean source formalizes the mixed extension and its zero-penalty case, subject to strict pinned compilation. We have not proved that genuine deletion-critical sequences must contain such low-cost rectangles, nor that avoiding them yields the desired sharp coefficient. The root remains open.
