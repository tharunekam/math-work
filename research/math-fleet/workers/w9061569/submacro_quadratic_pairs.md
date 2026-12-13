# Submacroscopic quadratic sectors at the nearest Ramsey bands (G26)

## Result and scope

Let d tend to infinity and N=d²+floor(d/2)+eta, eta in {0,1}. Let A be the adjacency matrix of an actual simple C4-free graph of minimum degree d. Suppose two disjoint pairs of roots of monic integral quadratics each occur with a common multiplicity within that pair, and together cover all but r=o(sqrt(d)) nonprincipal eigenvalues, counted with multiplicity.

If both pairs are mixed-sign, no such sequence exists. The case in which both multiplicities are macroscopic was proved at 69d673dec9b348370ae4b73b06215eb672e5e9d0 (mixed_quadratic_fifth.md). The new proof below treats the previously unhandled submacroscopic case. In fact the new part needs only that the macroscopic pair has zero trace, or that the submacroscopic pair is mixed-sign. The two pairs need not be irreducible.

Consequently an irregular six-distinct-eigenvalue nearest-band witness with quadratic principal irreducible factor and two mixed-sign nonprincipal integral quadratic factors is impossible for sufficiently large d, without any lower bound on either factor multiplicity. Same-sign small sectors and more than two multiplicity groups are not excluded here. This does not establish the canonical root or unrestricted forbidden orders at any offset.

## 1. Graph input and refined Perron expansion

Put N=d²+d/2+x, with bounded x. For large d the degree upper bound g_i(d-1)<=N-1 from the unique common-neighbor count forces g_i=d+u_i, u_i in {0,1}. Write alpha=mean(u), v=alpha(1-alpha), e=1/sqrt(N)*1. The graph is connected, because every component contains at least 1+d(d-1) vertices. Let L be the zero-common-neighbor off-diagonal leave. A²=J+diag(g-1)-L. Its row-count gives max leave degree O(d); on the zero-sum space, ||Az||²<=max_i(g_i-1+ell_i)||z||². By minmax all eigenvalues except the simple positive principal lambda have absolute value O(sqrt(d)). The compression C of A to e-perp has norm O(sqrt(d)). In this decomposition the first diagonal entry is d+alpha and the squared norm of the off-diagonal block w is v. Schur elimination gives

 lambda=d+alpha+w^T(lambda I-C)^(-1)w
       =d+alpha+v/d+O(d^(-3/2)).                 (1)

Here lambda>=d by the Rayleigh quotient and <=d+1 by the maximum row sum. All constants are absolute.

Writing u=alpha*1+z with z of sum zero and ||z||²=Nv gives u^T A u=Nd alpha²+O(N sqrt(d)). Each high-degree vertex has at most N-d² high-degree original neighbors: its leave row is N-d² minus its high-neighbor count, since g_i=d+1. Thus u^T A u <= N alpha (N-d²). Dividing by Nd implies alpha² <= alpha/2+o(1). Every subsequential limit of alpha belongs to [0,1/2].

The exact moments are tr A=0, tr A²=N(d+alpha), tr A⁴=N(2d²-d+(4d+1)alpha); the last is sum_i(2g_i²-g_i). Also tr A³<=N(d+alpha), since each original neighborhood induces a matching. Subtracting (lambda²-d)² from tr(A²-dI)² gives sum_nonprincipal (z²-d)²=O(d³).

## 2. Force a zero-trace macroscopic pair

Pass to a subsequence on which one multiplicity m is macroscopic and the other k=o(N); the both-macroscopic case is covered by the prior checkpoint. Then 2m/N tends to one. The macroscopic roots have squared magnitude d+O(sqrt(d)). If the small pair has opposite signs p,q, the elementary inequality

 |p+q| <= (|p²-d|+|q²-d|)/sqrt(d)

and the residual-energy bound imply k|p+q|=O(d sqrt(k))=o(N). The residual r eigenvalues have total trace O(r sqrt(d))=o(d), and the principal eigenvalue is d+O(1). The macroscopic pair's integral trace must therefore be zero exactly. If that trace is already assumed zero, no sign hypothesis on the small pair is needed.

Write the large pair as +/-sqrt(d+B), B integral. For the small pair put t=p+q, W_i=p^i+q^i. Exact zero adjacency trace gives kt=-d+o(d), so t is a negative integer for large d and k=O(d). The second moment, using W_2=O(d), then gives B=O(1). Pass to a subsequence with B constant and alpha convergent to alpha0.

The exact second and fourth moment identities, after removing the large pair and principal, give

 k[W_2-2(d+B)]/d² = alpha-B-1+o(1),
 k[W_4-2(d+B)²]/d³ = -1/2-2B+o(1).           (2)

For clarity, the residual r eigenvalues contribute O(rd) and O(rd²) respectively, and the subtraction of the large pair uses 2m=N-1-r-2k. In the fourth identity the coefficient 4alpha from tr A⁴ cancels the same coefficient from lambda⁴; the order N=d²+d/2+O(1) supplies the half. If k/d tends to zero, the second line would force B=-1/4, impossible. Hence k is bounded below by a positive multiple of d along the sequence. The integer a=-t is bounded; pass to a fixed a>=1. Then k/d tends to 1/a.

Let y be the limit of W_2/d; by (2) this limit exists. The two-root identity 2W_4=W_2²+2t²W_2-t⁴ yields the exact limiting system

 0<=alpha0<=1/2, y>=0,
 y=2-a*(1+B-alpha0),
 y²/2=2-a*(1/2+2B).                             (3)

The triangle-edge upper bound and 2W_3=3t W_2-t³ give

 2alpha0 <= 1/2+3y/2.                           (4)

Indeed tr A³=d³+(3alpha0-3y/2)d²+o(d²), because the large pair has zero odd power sums, k/d tends to 1/a, and the r residual nonprincipal cubes are o(d²).

## 3. Nonnegative fifth moment of a closed leave

This is the new graph-specific step. Let Q=J+dI-A². Its entries are zero or one (including the diagonal), so tr(AQ²)>=0. Exact trace expansion gives

 tr(AQ²)=tr[A(A²-dI)²]-2*(g^T A g-d*sum g)+N*sum g.

Here g=d*1+u, g^T A g=d²*N*(d+alpha)+2d*N*(d*alpha+alpha)+u^T A u. By (1) the principal contribution lambda*(lambda²-d)² has expansion

 d⁵+(5alpha-2)d⁴+(5alpha²-alpha+1)d³+O(d^(5/2)).

The large zero-trace pair contributes identically zero to tr[A(A²-dI)²]. The other pair uses the exact identities
 2W_3=3t W_2-t³,
 4W_5=5t W_2²-t⁵.
Thus k*(W_5-2d W_3+d²t)/d³ tends to -5y²/4+3y-1. The remaining r nonprincipal eigenvalues contribute O(r d^(5/2))=o(d³). For the other terms, u^T A u=Nd alpha²+O(N sqrt(d)), and N=d²+d/2+x. The d⁵,d⁴ terms cancel; the coefficient of d³ from the principal and row-sum terms is
 (5alpha²-alpha+1)-2*(x+3alpha/2+2alpha+alpha²)
 +2*(1/2+alpha)+(1/4+2x+alpha)
 =3alpha²-5alpha+9/4.
Hence nonnegativity of tr(AQ²) yields

 0 <= 3alpha0²-5alpha0+5/4+3y-5y²/4.             (5)

Unlike pure spectral moment integrality, this uses the entrywise nonnegative closed leave of an actual graph. It is valid whether or not the graph is regular, and neither uses a proposed leave template nor a triangle density assumption.

## 4. Exhaust the integer B cases

* B>=1: the right side of the fourth-moment equation in (3) is <=2-5a/2<0.
* B=0: y<=z=2-a/2<=3/2 and y²/2=z. Since 0<=y<=z, a positive z would give y²/2<=z²/2<z. So z=y=0, a=4 and alpha0=1/2. This contradicts (4).
* B=-1: y=2+a alpha0<=2+a/2, but y²/2=2+3a/2. Squaring the upper bound forces a>=4, and then y>=4.
* B<=-2: y>=2+a>=3.

In the two negative B cases, y>=3. Since 3alpha0²-5alpha0<=0 for alpha0 in [0,1/2], the right side of (5) is at most 5/4+3y-5y²/4<=-1, contradiction.

This exhausts B in the integers and finishes the submacroscopic theorem. Combining with the prior two-macroscopic proof excludes two mixed-sign quadratic sectors without lower multiplicity assumptions at both nearest bands. A full end-to-end Lean graph proof is not claimed; the companion module checks the pair Newton identities, Perron-row coefficient arithmetic, and the final scalar contradictions. Explicit degree thresholds and broader spectral families remain open.

## 5. Attribution and provenance

This continues the G26 registry checkpoint 3a16a8eb754b8eb56f767dbc360a593d74da0b33, not the older G16 or G25 checkpoints. W103's rounded cuts and G16's private pair/isolate results are not rederived or claimed here. The previous mixed-quadratic fifth proof handles the two macroscopic sector case; this new fifth-moment limit is for the distinct submacroscopic regime. Comprehensive literature novelty has not been established.
