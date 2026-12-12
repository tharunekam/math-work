# Duplicate signed terminal incidence is forbidden for pure exterior cuts

2026-12-12 UTC; w57 generation 3, run w57-erdos99-20261205. Written conditional mathematics, not independently reviewed or Lean-checked. Inputs: PURE-CUT-DIAMETER-STRADDLE.md (original-coordinate full-cardinality minimal P-core and strict cross-slack reduction), SIGNED-PURE-CUT-ACCELERATION.md. No optimality at the smaller core cardinality is assumed.

## 1. Two-cut exact obstruction, without any weighted residual estimate

Let C1,C2 be two nontrivial pure cuts of the original P-core H, with disjoint crossing unit-edge sets. Let chi_i be their binary membership functions and u_i the corresponding unit contact vectors oriented from 0 to 1; put v_i=J u_i. For each oriented original diameter e=(x,y), w_e=y-x, let s_ei=chi_i(y)-chi_i(x). Suppose the two signed incidence columns are equal up to a global sign. Complementing the second cut if necessary, assume s_e1=s_e2=s_e for ALL original diameter chords. Assume the signed crossing diameter vectors s_e w_e lie in an open halfplane: choose n with (s_e w_e) dot n>0 for all s_e nonzero. These assumptions hold in particular for two actual exterior tracks with the same nontrivial unordered split of original diameter terminals, by the consecutive-hull-block lemma. The crossing chord set is nonempty, by the earlier single-cut straddling theorem. We claim that these two cuts cannot coexist.

For any small t>0 translate each membership cell by
    z_x(t)=chi_1(x)(t a_1 v_1+t^2 b_1)+chi_2(x)(t a_2 v_2+t^2 b_2).
For a unit edge joining distinct cells, exactly one cut is crossed, say i; its squared length variation is 2t^2 u_i dot b_i+t^2 a_i^2+2t^3 a_i v_i dot b_i+t^4 |b_i|^2, with reversal of the edge orientation giving the same expression. For every crossing diameter the relative displacement is s_e[t(a_1 v_1+a_2 v_2)+t^2(b_1+b_2)]. Diameters with s_e=0 stay unchanged and have both endpoints in the same cell. All inactive cross pairs retain their strict slack by finiteness.

Case A: v_1,v_2 independent. The open cone of vectors h satisfying (s_e w_e) dot h<0 for every crossing e contains -n. Choose h in that cone outside the two lines span(v_1),span(v_2). Write h=a_1 v_1+a_2 v_2 with both a_i nonzero, and take b_i=0. Every crossing unit edge strictly lengthens by t^2 a_i^2, and every crossing diameter strictly shortens by its negative first derivative. No second-order correction is necessary.

Case B: v_1,v_2 dependent. Since they are unit vectors, v_2=+/-v_1. Choose a_1,a_2 in {+1,-1} so a_1 v_1+a_2 v_2=0. Take b_1=b_2=-epsilon n, with epsilon>0 small enough that 1-2epsilon u_i dot n>0 for both i (e.g. epsilon=1/(4(1+|n|))). Every crossing unit edge strictly lengthens for small positive t by its positive quadratic coefficient. Every crossing diameter has squared length change
    -4 epsilon t^2 (s_e w_e) dot n + 4 epsilon^2 t^4 |n|^2 < 0
for sufficiently small t. Again all crossing pairs have strict slack.

Both cuts have crossing unit edges, hence the membership partition is nontrivial. In either case the translations tend to zero and give all cross-cell distances strictly between 1 and D. The original full-cardinality P-core strict-slack reduction contradicts minimality. This argument does not need narrow directions, an angular separation bound, residual estimates, nested cuts, or positivity of the projection of every diameter onto each contact direction.

## 2. Exterior track terminal gaps and disjoint region trees

In the prior disk-crosscut description, mark the exposed occurrences of T original diameter terminals on the exterior boundary in their cyclic hull order. The T gaps are the open boundary intervals between consecutive terminal marks. Each exterior track has two endpoint incidences (not terminal marks); they cannot be in the same gap, since that would put all diameter terminals on one side and contradict the single-cut theorem. Two tracks cannot have the same unordered pair of gaps: they would induce the same unordered split of original terminals and hence the same signed diameter incidence after orienting membership bits. The preceding two-cut argument applies even if their arcs intersect. Thus the exterior tracks inject into unordered pairs of distinct terminal gaps.

For a pairwise disjoint family of r exterior crosscuts, the region adjacency graph is a tree on r+1 vertices. Each region has a well-defined set of original terminal marks. A terminal-free region cannot be a leaf (one incident cut would have no terminals on one side), nor have degree two (the two incident cuts would induce the same unordered terminal split). Consequently all terminal-free regions have degree at least three. If U counts occupied regions and Z counts terminal-free regions, U<=T, and for a nontrivial tree the degree identity gives
    3 Z + U <= 2(U+Z-1),
so Z<=U-2 and r=U+Z-1<=2U-3<=2T-3.
More precisely Z<=L-2 where L is the number of leaves. Every degree-two region therefore contains an original diameter terminal; this applies to arbitrary disjoint pure exterior tracks, not just near-parallel stable families. A nested chain of r tracks necessarily has a terminal in each of its r+1 bands, giving r<=T-1 directly. The conclusions are about actual original terminals, not auxiliary labels.

## 3. Scope

The local two-cut obstruction yields a new simple finite certificate: duplicate signed incidence columns are forbidden, even if the tangents differ substantially. It may rule out some artificial mixed-angle incidence models before any residual or rank calculation. It does not bound the number of actual tracks strongly enough to contradict the global matching: T=O(D) and the available track count can still be linear. No extraction of a violating family from the original positive-density nonunit matching, off-core exchange, or exact unit triangle theorem is claimed.
