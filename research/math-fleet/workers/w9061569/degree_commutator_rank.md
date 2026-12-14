# Degree-commutator rank obstruction, independent of triangle-free incidence

Auxiliary actual-graph result at every fixed Ramsey offset. Continues partition_residual_capture.md and earlier G26 centered cross-block fourth moments. Does not repeat G16 isolated-leave/two-vertex component classifications, and does not solve the Ramsey root. The rank inequality is elementary linear algebra; the new use here is a quantitative shifted-leave rank/row-impurity obstruction for every nondegenerate limiting degree distribution, even when tau=0.

## Exact finite theorem

Let A be the adjacency matrix of a simple C4-free graph, g its degree vector, D=diag(g-1), J the all-one matrix, L the zero-common-neighbor leave. Then A^2=J+D-L. Define B=[A,D]=AD-DA. For arbitrary real gamma !=1 and lambda let M=L-gamma D-lambda I. Exactly
  [A,M-J]=(1-gamma)B.
Since rank of a commutator [A,F] is at most 2 rank(F), and J has rank at most 1,
  rank(B)<=2(rank(M)+1).                              (1)
This holds for EVERY shift, including varying gamma_d !=1 and lambda_d. No positivity or regularity of the leave is assumed. gamma=1 is not covered by this argument.

Put w_ij=(g_j-g_i)A_ij=B_ij and s_i=sum_j w_ij^2. B is skew-symmetric. Because distinct vertices have at most one common original neighbor, for i!=k the square of (BB^T)_ik is sum_j w_ij^2 w_kj^2 (only one term can be nonzero). The diagonal is s_i. Therefore
  F2=tr(BB^T)=sum_i s_i,
  F4=tr((BB^T)^2)=2 sum_i s_i^2-sum_ij w_ij^4.       (2)
For F4>0, squared singular values and Cauchy-Schwarz give rank(B)>=F2^2/F4. Combine with (1) for a finite graph certificate
  rank(M) >= F2^2/(2F4)-1.
If there are exactly two degrees with classes H and V\H, cross adjacency X=A[H,V\H], the commutator is a nonzero scalar times [[0,X],[-X^T,0]]. Hence rank(B)=2 rank(X) and the exact bound improves to rank(M)>=rank(X)-1. This is independent of the amount of leave clustering or the fraction of original triangle-free edges.

## Centered asymptotic improvement

N=(d+j)^2+floor((d+j)/2)+eta, fixed j>=0, eta in {0,1}, d->infty. As usual g_v=d+r_v, the bounded integer surpluses have limiting mean alpha, variance V>0 and fourth central moment mu4. Let u=1/sqrt(N), D as above. Prior centered adjacency bound gives ||A-d uu^T||op=O_j(sqrt(d)); it follows also from the minmax bound for A^2, the principal eigenvector within O_j(1/d) of u, and lambda_1=d+O_j(1).

For any degree class S, centered mixing gives ||A1_S-d(|S|/N)1||_2=O_j(sqrt(Nd)). There are boundedly many classes. Hence uniformly in the bounded surplus values, s_v/d differs in normalized L2 by o(1) from
  (r_v-alpha_d)^2+V_d,
where alpha_d,V_d are the empirical moments. The exact finite identity (2) gives
  F2/(Nd)->2V,
  F4/(Nd^2)->2(mu4+3V^2).
Indeed average of [(r-alpha)^2+V]^2 equals mu4+3V^2; the entry fourth sum is O_j(Nd), negligible.

It is essential to remove the principal two-dimensional skew commutator. Set B1=[d uu^T,D], B0=B-B1. With v=(D-u^T D u)u, u^T v=0, ||v||^2=V_d, B1=d(uv^T-vu^T), rank<=2, singular values d sqrt(V_d) twice. Thus tr B1^4=2d^4 V_d^2. Since ||B0||op=O_j(sqrt(d)) (replace D by D-(d-1)I), all mixed terms of tr(B0+B1)^4 have rank<=2 and at least one B0 and B1. Their total is O_j(d^(7/2))=o(Nd^2). Also ||B1||_F^2=O_j(d^2) and ||B||_F^2=O_j(Nd), so the second-moment removal costs o(Nd) by Cauchy-Schwarz. Skew-symmetry gives tr(B0^4)=tr((B0 B0^T)^2). Since N/d^2->1,
  tr(B0 B0^T)/(Nd)->2V,
  tr(B0^4)/(Nd^2)->2(mu4+2V^2).
As rank(B0)<=rank(B)+2<=2 rank(M)+4, the singular-value moment rank lower bound now gives, UNIFORMLY over all gamma!=1, lambda,
  liminf rank(L-gamma D-lambda I)/N >= V^2/(mu4+2V^2).     (3)
The uncentered denominator mu4+3V^2 would be strictly weaker. This reuses the previous centered fourth-moment technique, not its spectral concentration conclusion.

For the two-degree profile (nearest bands, g=d or d+1), let p be the limiting higher-degree fraction, 0<p<=1/2, q=p(1-p). V=q, mu4=q(1-3q). Thus (3) simplifies to
  liminf rank(L-gamma D-lambda I)/N >= q/(1-q).
At mean saturation p=1/2 this is 1/3, including gamma=lambda=0 and every scalar shift of L. Consequently the multiplicity of any individual leave eigenvalue is at most (2/3+o(1))N. No lower bound on tau is needed. At p=0 this theorem is vacuous; it is not an exclusion of regular witnesses.

## Structural consequence for arbitrary coarse leave partitions

For any partition Pi with k cells, let E be the projection onto their normalized indicators. Define h(Pi) as the number of rows of L having a nonconstant restriction to at least one cell. Then rank(L(I-E))<=h(Pi) by its zero rows, and rank L <= rank(LE)+rank(L(I-E)) <= k+h(Pi). Hence
  h(Pi) >= rank L-k >= rank(B)/2-1-k.
If a row has a mixed cell of size s with ell in [1,s-1], its contribution to the preceding impurity I(Pi) is at least ell(1-ell/s) >= (s-1)/s >= 1/2, since (ell-1)(s-ell-1)>=0. Therefore
  I(Pi) >= h(Pi)/2 >= (rank L-k)/2.                  (4)
At mean saturation, EVERY partition into o(N) cells has (1/3-o(1))N mixed rows and I(Pi)>=(1/6-o(1))N. This rules out exact low-dimensional leave-twin partitions and even a model constant on each cell except o(N) rows, irrespective of tau or leave triangle clustering. The same conclusion holds for general positive-variance profiles with q/(1-q) replaced by V^2/(mu4+2V^2). It is distinct from the stronger-scale Nd heterogeneity debit in partition_residual_capture.md, which requires positive incidence or missed cubic energy. Neither result establishes positive normalized Nd impurity at tau=0; many rows with O(1) errors may still satisfy both.

A symmetric block-constant approximation to L with k=o(N) cells and errors confined to the rows or columns of h exceptional vertices has rank<=k+2h. Hence (3) requires h/N>=V^2/[2(mu4+2V^2)] asymptotically. This is a vertex-exception count, not a lower bound on edit density normalized by Nd.

## Exact computational and Lean scope

Actual small C4-free graphs, including irregular nearest-band atlas-127 (N=6,d=2, degree list 2,2,3,3,2,2, cross rank=2, rank L=6), give finite positive controls. Exact Python rational audit: 137 graphs (109 irregular), 137 centered fourth expansions, 106 nonzero commutators, 78 positive rank lower bounds, 2 equality cases of the unshifted rank budget (not claimed nontrivial), 2192 affine-shift rank ledgers, 36 two-class cross checks, 3 nearest-band two-class controls, 821 row checks (27 positive partition rank bounds), 99 Bernoulli moment checks and 5050 impure-row rational checks. The same graph controls overlap the partition residual audit. Two final runs byte-identical; source SHA256 121ef708448b0fd47da794c91c9c3f0f37232764bd409ba0eb1cd54c49f8d5a7, output SHA256 92ccab9682f80e9b21f6a983919f675151b771e9c1460c72a22b97fab976fdf9. Local attachment source/results, not claimed remotely archived. Matrix rank/commuting perturbation and scalar support in DegreeCommutatorRank.lean; full graph extraction and limiting singular-value argument mathematical. No universal forbidden orders, no exact canonical proof, no comprehensive literature novelty claim.
