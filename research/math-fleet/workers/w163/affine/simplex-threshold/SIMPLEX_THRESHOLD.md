# Generic non-affine simplex witnesses: sharp thresholds and exact local normal form

This follows ../independent-lift-threshold/INDEPENDENT_LIFT_THRESHOLD.md and the exact repeated-sum law in ../collision-grid/EXACT_COLLISION_LAW.md. It addresses the proposed non-affine witness route rather than optimizing another flat entropy constant. These are internal research results, not the prize-root solution or an external originality claim.

Let V=F_2^m. Independently give each two-dimensional linear direction plane a fair bit t, and each unordered graph edge a fair bit g. Compatibility means all tetrahedra have even triple parity. A simplex of size a means an affinely independent set, translated to contain 0, with independent nonzero vectors v_1,...,v_(a-1); put v_0=0. Let r_ij=v_i+v_j. All roots r_ij (i<j) are distinct. A triple has a unique direction plane, since its three nonzero vectors are r_ij,r_ik,r_jk; two distinct index triples cannot give the same plane. Write T_a=binom(a,3), U_a=binom(a-1,2), D_a=T_a-U_a=binom(a-1,3).

## 1. Diagonal simplex splits: exact normal form

Consider lower A={v_i} and upper A+s (the new coordinate is understood). Their image graph has vertices s and s+r_ij; its edges are the cone edges from s to every root and the edges between roots sharing exactly one index. Indeed each row or column of the grid consists of a translate of A, and affine independence rules out any other collision. Thus n=1+binom(a,2), E=(a-1)binom(a,2), and E-n+1=3T_a. For each triple i,j,k the three edges between its three roots are distinct, and each non-cone edge occurs in exactly one such triangle.

Normalize graph g by switching at s, i.e. g'(x,y)=g(x,y)+g(s,x)+g(s,y) (all bits in F_2; set g(s,s)=0). The split is compatible iff (i) the old t on A is compatible, and (ii) for every i,j,k the three normalized graph edges among s+r_ij,s+r_ik,s+r_jk all equal the old triple bit t_ijk.

Necessity: use the 3+1 tetrahedra with fixed vertex of the other half at i, j and k. The mixed triples are the edges of the corresponding row, so their sum is the normalized edge in (ii). Sufficiency: choose a symmetric zero-diagonal primitive alpha on A with triangle sums t (normalize alpha(0,i)=0 and define the other edges by the anchored triple). With u(x)=g(s,x), define p(i,j)=alpha(i,j)+u(s+r_ij), with r_ii=0. For any grid edge with fixed j, the primitive contribution p(i,j)+p(k,j)+alpha(i,k) is the old triangle t_ijk plus the cut u(s+r_ij)+u(s+r_kj). This equals g on its image by (ii) or, when i=j or k=j, by the cone normalization. The column identity is identical. The exact mixed-grid criterion proves sufficiency. No constraint on edges outside the image graph is needed.

Old t has 2^U_a compatible assignments out of 2^T_a, by the anchored primitive construction; hence old probability 2^-D_a. Conditional on all cone edges and any compatible t, the 3T_a other graph bits are fixed. Thus the exact joint probability is 2^-(D_a+3T_a). The graph-only event that SOME internally compatible old pattern can work has probability 2^-(3T_a-U_a), because every permissible old pattern is recovered uniquely from the three normalized edges, and all such patterns are realizable. This graph-only property is not just an affine-flat switched-Cayley restriction.

## 2. Balanced transverse simplex splits

Let A and B each contain 0 and have a-1 independent nonzero vectors, and require their combined 2a-2 vectors independent. Translate B by s. The image grid is injective, with n=a^2 and E=2a binom(a,2)=a^2(a-1). Old triple direction supports on the two simplexes are disjoint. The exact mixed-grid law gives joint probability 2^-R where
 R=2D_a+E-n+1=2D_a+a^2(a-2)+1.
For the graph-only event that SOME compatible old pattern on the two halves works, the exponent is E-n+1-2U_a. Distinct old patterns give disjoint graph events: row and column graph triangle parities recover the two patterns. Every compatible pair extends to a genuine shared old direction template because its old direction supports are disjoint, so the exact count applies. More generally, for transverse simplexes of sizes a,b the joint exponent is D_a+D_b+ab(a+b-4)/2+1. Its leading cubic term is (a+b)^3/6, independent of the split ratio; we prove the sharp second-moment threshold only for balanced halves.

## 3. A common-support bound for the non-affine events

For a simplex, and ANY linear subspace W of its direction space, declare i~j iff r_ij in W (include i=j). This is an equivalence relation because r_ij+r_jk=r_ik. If the blocks have sizes n_l, the span of all their internal roots has dimension sum_l(n_l-1): identify the simplex direction space with the even-weight subspace of F_2^a, sending e_i+e_j to r_ij, and take a star basis separately in every disjoint block. Denote this dimension by h0<=dim W. The number of roots in W is sum binom(n_l,2)<=binom(h0+1,2), and the number of triple planes lying in W is sum binom(n_l,3)<=binom(h0+1,3). The inequalities follow by merging blocks with excess sizes x,y: binom(x+1,j)+binom(y+1,j)<=binom(x+y+1,j), j=2,3, by identifying one point in two otherwise disjoint sets and counting their j-subsets. This works for singleton blocks too.

Take any two configurations with direction spans H,J and intersection dimension h. Every shared old direction plane lies in H intersection J. Every shared graph edge has a difference in H intersection J, independent of the two chosen translations. For a diagonal simplex, a fixed root occurs as the difference of exactly a-1 graph edges: its cone edge and one edge for each other index. Thus the total number t_common of shared independent input bits is at most
 B_diag(h)=binom(h+1,3)+(a-1)binom(h+1,2).
For graph-only events drop the first term. In the transverse case there are two disjoint root classes in H; put h_A,h_B equal to the dimensions spanned by roots of each class in H intersection J. They satisfy h_A+h_B<=h, h_A,h_B<=a-1, because the two spans are in direct sum. Each root direction occurs in exactly a edges. Hence
 B_trans<= sum_{i=A,B} [binom(h_i+1,3)+a binom(h_i+1,2)].
Again drop the old-plane terms for graph-only events. In particular, for BOTH configurations B<=h(2a^2/3), or h(a^2/2) for graph-only events, since for 1<=x<=a-1,
 binom(x+1,3)/x=(x^2-1)/6<=a^2/6,
 binom(x+1,2)/x=(x+1)/2<=a/2.
These bounds include h=0, when the events are exactly independent even if their translated vertex sets intersect in a point.

For arbitrary events F,G defined by independent fair input bits with t_common shared coordinates, P(F and G)<=2^t_common P(F)P(G). Condition on the shared coordinates: if f(z),g(z) are the conditional probabilities, then sum_z f(z)g(z)<= (sum_z f(z))(sum_z g(z)), since all entries are nonnegative. This avoids falsely treating rank constraints on the overlap as independent. It applies to graph-only events as well.

## 4. Sharp leading-order thresholds

Use ordered independent vectors and all s as configurations; repetitions representing the same event do not affect the implication X>0. For a direction span of dimension l, the number of ordered independent l-tuples in V is prod_{i=0}^{l-1}(2^m-2^i), so the number of configurations (including s) has log_2 equal to (l+1)m+O(1) if m>=l+1. Each span is uniformly distributed over l-spaces. In the diagonal case l=a-1; in the transverse case l=2a-2.

The above probabilities give the following sharp thresholds as a->infinity, with fixed relative margins:
  joint old+graph, BOTH families: m ~ (2/3)a^2;
  graph-only possible old pattern, BOTH families: m ~ a^2/2.
Below (1-eps) times the stated threshold, expected count tends to 0 by the exact probability and count. If m<l, there are no configurations at all.

For the upper direction, let c=2/3 or 1/2 respectively and m>=(1+eps)c a^2. The standard Gaussian subspace count gives, for a fixed H and random l-space J,
 Pr(dim H intersection J=h)<=16*2^(-h(m-2l+h)).
This follows by counting h-spaces of H and bounding the probability each lies in J, as in RANDOM_FLAT_THRESHOLD.md. The normalized variance is bounded by
 16 sum_{h=1}^l 2^(-h(m-2l+h-c a^2)).
Indeed h=0 gives independent events, and for h>=1 the normalized joint factor is at most 2^(h c a^2) by Section 3. Since m-2l-c a^2>=eps*c*a^2-4a tends to infinity, this geometric sum tends to zero. Chebyshev then proves existence with high probability. This proof counts dependencies between different translations as well as between overlapping direction spans, including coincident events.

## 5. Implications and next mathematical step

These generic non-affine witnesses of size k=2a have joint threshold m~k^2/6, as opposed to the affine lifted threshold m~2a^2/[3(log_2 a+1)] when a is a power of two. Thus simply replacing a flat with an affinely independent half, either with repeated diagonal sums or with an injective transverse grid, does NOT fill the gap near the old flat threshold. In particular the exact repeated-sum economy of diagonal simplexes is offset by the reduced number of choices. The common-support bound is a useful reusable estimate for intermediate configurations: instead of counting a whole intersection subspace's 2-planes, count only supported root directions and their multiplicities. The next candidate class is a union of several affine cosets with independent quotient representatives (intermediate additive structure), not another generic simplex. The unequal-split formula alone does not prove its sharp threshold. No conclusion on arbitrary/adaptive graphs or the unrestricted Ramsey root follows.

Prior methods: elementary simplex root matroid, exact grid law from earlier W163, first/second moment and Gaussian incidence. No claim of external priority. The executable audit checks exact GF(2) ranks, the cone normal form, and common-support inequalities. Lean helpers cover elementary normal-form identities, not the asymptotic theorem; no stock root checker or submission. Preserve all W99 priority exclusions and unrelated W72 receipts.
