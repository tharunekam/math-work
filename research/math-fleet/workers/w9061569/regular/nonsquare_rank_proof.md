# Nonsquare bulk-rank obstruction for the irregular minimum-degree problem

Independent verification scope; not a solution of Erdos552.erdos_552.parts.ii. The adjacency-square identity and centered bound are the W18/G16 baseline, not claimed as new. The rational nonsquare-eigenspace multiplicity is also the existing LeaveParity mechanism. The contribution here is the quantitative rank/trace combination and an infinite separating construction at the actual minimum-degree scale.

## Theorem

Let G be a simple C4-free graph on N vertices, of minimum degree d>=2, with adjacency A, degree vector g, and leave L (a pair is a leave edge iff its common-neighbor count is zero). Define B=A^2=diag(g-1)+J-L and K=N-2-d(d-2). Suppose d^2>K. For every positive nonsquare integer q put r=rank_Q(B-qI). Then

    N-r is even,   r>=2,   d^2 <= (r-1)^2 K.

In particular if K=O(d) at a fixed Ramsey offset, r=Omega(sqrt(d)). The conclusion is simultaneous for all q and requires no regularity, no partition, and no prime order. The rank can be computed directly from the prescribed degree-labelled leave, without a square-root search.

Proof. The leave degree at vertex i is ell_i=N-1-sum_{j~i}(g_j-1) because the two-step endpoints through different neighbors are disjoint after removing i. Hence g_i-1+ell_i <= N-2-(d-2)g_i <= K. For real x orthogonal to 1, x^T B x = sum_i (g_i-1)x_i^2-x^T L x <= sum_i (g_i-1+ell_i)x_i^2 <= K||x||^2, by 2|x_i x_j|<=x_i^2+x_j^2 on every leave edge. This is the prior centered estimate; K>=0 whenever N>=2 since B is positive semidefinite. By the min-max principle at most one eigenvalue of B, counted with multiplicity, exceeds K. By the Rayleigh quotient of 1 for A, its largest eigenvalue rho>=average degree>=d. Thus rho^2>K, it is simple in B and all other eigenvalues of A have absolute value at most sqrt(K).

The rational kernel U=ker(B-qI) is A-invariant, and on U the endomorphism A satisfies X^2-q. Since q is nonsquare, X^2-q is irreducible over Q. Its real eigenvalues +sqrt(q), -sqrt(q) have equal multiplicity by rationality of the characteristic polynomial; in particular dim U=N-r is even and trace(A|U)=0. The principal eigenvalue cannot be in U: otherwise its negative conjugate would give a second eigenvalue of B larger than K. Symmetry implies U-perp is invariant (equivalently work in a real orthonormal eigenbasis). Since tr A=0, the r-1 other eigenvalues of A on U-perp sum to -rho. Each has absolute value <=sqrt K. Thus d<=rho<=(r-1)sqrt K; r>=2 and squaring gives the assertion.

Generalization: replace B-qI by P(B) for any nonzero rational polynomial P for which every irreducible factor of P(X^2) over Q is an even polynomial. On ker P(B), the rational characteristic polynomial of A is a product of these even factors, so the trace is zero and its dimension even. The principal eigenvalue cannot occur there for the same conjugate-pair reason. The same bound holds with r=rank P(B). No assumption on distinct roots of P is needed because A is real symmetric. This is a possible exact multi-bulk filter.

## Infinite candidate family, including the true Ramsey reduction scale

Take an odd prime q and the projective plane PG(2,q), with N=q^2+q+1 points. On normalized projective vectors use the nondegenerate symmetric form xz'+zx'-2yy'. Let C0 be the symmetric binary matrix of orthogonality, including loops. Every row has q+1 entries 1 and any two distinct rows have exactly one common 1, hence C0^2=qI+J. The isotropic points (the loops) are [1:t:t^2] for t in F_q and [0:0:1], exactly q+1 (even).

Fix h>=1 and q>h. Choose the nonisotropic center [0:1:0] and h distinct nonisotropic neighbors (there are q-1, on y=0 excluding the two isotropic points). Delete those h off-diagonal incidences in both directions. Write C=C0-E where E=e_v w^T+w e_v^T and w is the indicator of these h neighbors. C is still symmetric binary, with row sums g consisting of one q+1-h, h entries q, and all remaining q+1 (when h=1 these two exceptional classes coincide). Let B=C^2 and d=q+1-h. Diagonal B equals g, off-diagonal entries belong to {0,1} by monotonicity, so B is precisely a candidate of the form diag(g-1)+J-L. Handshaking passes: sum g= N(q+1)-2h is even. The loops are not claimed to be a legitimate simple graph.

Every ordinary signed integer squared-norm test passes because B=C^T C and C is integral; all rounded indicator cuts pass by the binary Gram representation. The determinant is a square integer. In fact C is nonsingular: C0 has smallest singular value sqrt(q), E has operator norm sqrt(h)<sqrt(q), so ||Cx||>0 for x!=0. B is positive definite. All integer walk moments pass: g=C1 and C commutes with B, so g^T B^j g=1^T B^{j+1}1 for every j>=0.

However

    B-qI=J-C0E-EC0+E^2.

Its image is contained in span(1,im E,C0 im E), dimension at most 5. So r<=5. Here K=(2h+1)q-h^2. If q>=34h+14 then

    d^2-16K = q(q-34h-14)+(h-1)^2+16h^2 > 0.

The theorem excludes this prescribed degree-labelled leave from every simple C4-free realization. In fact the proof excludes any rational symmetric zero-trace root with a positive eigenvalue >=d and the stated centered bound. This construction uses a bounded-rank incidence perturbation, not the previous walk-moment separating families; it passes *all* walk moments. It does not claim to pass every previous parity or modular trace test.

For the checked R2 minimum-degree reduction (d+k)^2<=n=N-d, choose fixed h>=k+2 (k a positive integer). Then d+k<=q-1 while n=q^2+h, so the inequality holds for all sufficiently large q. Odd primes are unbounded. Thus at every fixed k there are excluded prescribed candidates of unbounded minimum degree at the true reduction scale. This is NOT nonexistence of every graph at those orders. The regular-factor and actual all-leaf nonexistence goals remain open.

## Audit and formal status

The Python audit enumerates all labelled simple graphs on 1..6 vertices, then checks exact rational ranks on those satisfying the finite hypotheses. Genuine larger controls are loop-deleted projective polarity graphs at q=3,5,7. The candidate matrices are materialized at q=5,7,11; large exclusion rows use the proved symbolic rank bound, not huge matrix computations. All arithmetic checks use integers or Fraction. The candidate Lean module contains the scalar trace endgame and the explicit star threshold; it does not formalize the full spectral or projective-plane construction. Kernel status must be read from the actual pinned checker, not inferred from the source.
