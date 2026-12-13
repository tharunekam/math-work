# Edge-retained exact quartic obstruction, beyond bounded exceptional rank

## Statement
Let d tend to infinity through integers, N=d²+floor(d/2)+eta, eta in {0,1}. Let G be simple C4-free with minimum degree at least d. Fix a real a>=2 and write
    k=2(a-1), c=a(a-1), b=c-(2a-1), s0=(2a-1)d,
    P(X)=(X²+X-d)(X²-(2a-1)X+c-d).
Count r nonprincipal adjacency eigenvalues, with multiplicity, on which P does not vanish. Then
    liminf r/sqrt(d) >= [a(5a-8)/(4(a-1))] / [(9/4)*sqrt(5/2)].
This includes regular and irregular graphs. No exact-pronic assumption is needed: in the exact-pronic case d=h(h+1) the distinguished roots are h,-h-1,h+a,-h+a-1. For a=2 the coefficient is 4/(9 sqrt(5/2)); for a=3 it is 7/(6 sqrt(5/2)). It follows, using the existing reductions in pronic_bulk_pair.md, pronic_closed_leave_cubic.md and pronic_rank_one_lattice.md, that the entire fixed nonnegative integer trace exact-pronic bulk-pair family requires r=Omega(sqrt(d)), not merely a fixed number of exceptions. The reductions there were proved mathematically and are not yet end-to-end Lean verified. This is not an unrestricted forbidden-order theorem and does not settle the Ramsey root.

## 1. Degree concentration and triangle count with r=O(sqrt(d))
It suffices to consider a subsequence with r/sqrt(d) bounded, since any smaller liminf admits such a subsequence. Write A for adjacency, J for all ones, u_i=deg(i)-d, alpha=mean u, H=Au, q_i=(A³)_ii, T=tr(A³). The C4-free pair capacity deg(i)(d-1)<=N-1 gives u_i in {0,1} for sufficiently large d. Set
    Q=J+dI-A², s=N+d-d², F=Q-A.
The matrix Q is symmetric binary nonnegative, diagonal 1-u_i, row sum s-d*u_i-H_i, operator norm <=s. We have tr(AQ)=N(d+alpha)-T. For the signed quartic define
    K=F²-c F+a(AF+FA).
Put F*=dI-A²-A. Then F=F*+J and K-P(A) is a sum of outer products with columns in span{1,F*1,A1}, hence rank <=3. Indeed the difference is F*J+JF*+J²-cJ+a(AJ+JA). The matrix K is symmetric, has rank <=r+4 and norm O_a(d²), since ||F||<=s+d+1. Its exact diagonal is
    K_ii=N-d²-d*u_i-H_i-u_i-k q_i-c(1-u_i).
For proof, (F²)_ii=(Q²)_ii-2(AQ)_ii+(A²)_ii=s-d*u_i-H_i-deg(i)+2q_i, and (AF+FA)_ii=-2q_i. On every high vertex K_ii<=-d/2 since eta<=1, H_i,q_i>=0 and c,k>=0. For a real symmetric matrix the sum of absolute diagonal entries is at most the sum of absolute eigenvalues, by the orthonormal spectral decomposition. Thus the number of high vertices times d/2 is <=O_a((r+4)d²), implying alpha=O_a((r+4)/d)=o(1). Also |tr K|/(Nd)=O_a((r+4)/d)=o(1). Sum its exact diagonal, use mean H=(d+1)alpha, and divide by Nd. Since (N-d²)/d->1/2, this gives
    rho:=T/(Nd) -> 1/(2k)=1/[4(a-1)].
No bounded-r restriction, eigenvector delocalization or compactness of coordinate laws is used.

## 2. Retain the original-edge diagonal terms
Define the integral matrix for integral a (real matrix otherwise)
    S'=Q²+k AQ-bQ+cA.
For distinct vertices i,j, nonnegative Q gives
    (Q²)_ij >= (Q_ii+Q_jj) Q_ij,
by retaining the i and j summands of the product and using symmetry. Multiplying by A_ij and summing, with A_ii=0, yields
    tr(AQ²) >= 2 tr(AQ)-2(d+1)Nalpha.
In fact the discarded high-diagonal sum is 2 sum_{i,j} u_i A_ij Q_ij <=2 sum_i u_i deg(i).
Also (A²)_ij Q_ij=0 off diagonal by binary codegrees and Q_ii=1-u_i, so
    tr(A²Q)=Nd(1-alpha),    tr(A²)=N(d+alpha).
The exact trace lower bound is therefore
    tr(A S') >= (2-b) tr(AQ)+k Nd(1-alpha)+c N(d+alpha)-2(d+1)Nalpha.
This bound does not assume commutation of A and Q. It retains the actual diagonal contributions to Q² on original edges, at the Nd scale, rather than making an entrywise approximation on all N² pairs. In particular it is valid with either sign of 2-b. Since rho has the limit in section 1, we obtain
    liminf tr(A S')/(Nd) >= k+c+(2-b)(1-1/[4(a-1)]).         (1)

## 3. Exact annihilation removes the bulk on the sparse-edge trace
For any real x and g=d-x², expansion gives
    g²+k x g-b g+c x = P(x)+s0.                             (2)
The exact cancellation of the four bulk roots is essential: replacing the left side merely by s0+O(sqrt(d)) on those roots does not control the trace at the Nd scale.

For completeness center the irregular principal mode. For every mean-zero vector y, y^T A² y<= (d+s)||y||² by Q=J+dI-A² and ||Q||<=s. Min-max for A² then gives |mu|²<=d+s for every nonprincipal adjacency eigenvalue, as the Perron eigenvalue lambda>=d is the unique absolute principal mode for large d. Write E for its orthogonal projector, e=1/sqrt(N). The identity ||(A-dI)e||²=alpha and the nonprincipal bound imply ||(I-E)e||=O(sqrt(alpha)/d), lambda-d=o(1), and ||J-NE||=O(d sqrt(alpha))=o(d), rank<=2. Put Q*=dI-A²+NE; it commutes with A, its principal eigenvalue q0=N+d-lambda² satisfies q0/d->3/2, and its nonprincipal eigenvalues are d-mu². Both Q and Q* have norm O(d).
Let S'*=(Q*)²+k A Q*-bQ*+cA. The difference S'-S'* is a sum of bounded-rank terms each of norm O_a(d² sqrt(alpha)), by Q²-(Q*)²=(Q-Q*)Q+Q*(Q-Q*). Multiplying by A and taking the trace costs O_a(d³ sqrt(alpha))=o(Nd) (use |tr M|<=rank(M)||M||). Hence the trace can be evaluated with Q*, without replacing J by a commuting matrix inside an exact graph identity.

Subtract s0 I, which has zero trace against A. By (2), every distinguished nonprincipal eigenvalue contributes exactly zero to tr(A(S'*-s0 I)). Its principal contribution divided by Nd tends to
    C=(3/2)²+k(3/2)=3a-3/4.
Every exceptional eigenvalue mu contributes mu P(mu). Uniformly on |mu|²<=d+s,
    |P(mu)-(d-mu²)²|=O_a(d^(3/2)),
    mu P(mu) <= ((9/4)*sqrt(5/2)+o(1)) d^(5/2),
since |d-mu²|<=s=(3/2+o(1))d. The error is uniform; no restriction on signs of exceptional eigenvalues is needed. Thus
    tr(A S')/(Nd) <= C + ((9/4)*sqrt(5/2)+o(1)) r/sqrt(d)+o(1).    (3)

## 4. Strict gap and consequence
Subtract C from the right side of (1). Direct rational algebra gives
    k+c+(2-b)(1-1/[4(a-1)])-C = a(5a-8)/(4(a-1)) >0.
At a=2 the lower trace limit is 25/4 and C=21/4, gap 1.
At a=3 the lower trace limit is 87/8 and C=33/4, gap 21/8.
Combining (1) and (3) proves the claimed liminf. This rules out ALL bounded exceptional ranks in the balanced trace-three and trace-five nearest-band families, including the prior finite-quotient equality and next-rank abstract controls (which were never graph constructions). It is strictly stronger than their bounded-rank exclusions.

The earlier fixed nonnegative trace reductions say that if r=o(sqrt(d)) in the exact-pronic four-integral-root bulk-pair family, then on a subsequence the other roots are precisely h+a,-h+a-1 with a=2 or 3. The present result contradicts either case, hence r=Omega(sqrt(d)) for each fixed nonnegative trace in that family. An explicit coefficient for unbalanced or varying roots is not claimed. The proof uses the sparse-edge trace of an exact polynomial cancellation, not the previous rounded cut, private-pair, or weak-limit rectangle results.

## Verification boundary
The graph/spectral asymptotic argument above is mathematical. The accompanying Lean auxiliaries check polynomial algebra, a retained-entry matrix inequality, and the scalar gaps; they do not formalize the full asymptotic theorem or the canonical prize statement. Small actual graph controls can test the finite trace identities even when their orders or spectra are outside the asymptotic hypotheses. No claim of external novelty or a large Ramsey-band realization is made.
