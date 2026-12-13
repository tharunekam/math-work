# Irregular extension: diagonal-precision Perron cancellation

## Statement

Let d=h(h+1) tend to infinity, N=d²+d/2+eta with eta=0 or 1, and G be a simple C4-free graph of minimum degree at least d. Fix a=2 or 3 and count r all nonprincipal adjacency eigenvalues with multiplicity outside {h,-h-1,h+a,-h+a-1}. For bounded r, the mean original degree surplus alpha satisfies alpha=O(d^(-3/2)); in particular d*alpha->0 and the number of high-degree vertices is O(sqrt(d)). The regular quartic diagonal residue bound of pronic_regular_rank_two.md then remains valid, even though the uniform projection cannot simply replace the Perron projection at diagonal precision.

Consequently at d/2+eta=0 mod8, r>=3 for sufficiently large d, both regular and irregular. For a=2, mod4 suffices; for a=3, d/2+eta=0 or 1 mod8 gives r>=4 eventually, the residue-zero equality case being excluded by the saturation argument in Section 5. The direct trace bound also excludes a=3 with r<=2 at residues 6 and 7 mod8. Combined with the preceding fixed-trace reductions, this excludes the fixed-nonnegative-trace exact-pronic bulk-pair family with r<=2 along the selected progressions, with no regularity assumption. The explicit 10^12 threshold in the regular note is not claimed for this irregular extension. Neither result proves the unrestricted Ramsey root.

## 1. A sharper initial bound on the number of high-degree vertices

For d>4, local C4-free capacity deg(v)(d-1)<=N-1 forces deg(v)=d+u_v with u_v in {0,1}. Put alpha=mean u, H=A u, q_v=(A³)_vv, F=J+dI-A²-A, t=2a-1, L=a(a-1). Use the finite residual from pronic_bulk_pair.md,
    K=F²-LF+(t+1)(AF+FA)/2.
It differs from the annihilating polynomial (dI-A²-A)²-L(dI-A²-A)+(t+1)A(dI-A²-A) by a rank<=3 matrix. The polynomial is precisely P(A), where P(X)=(X²+X-d)(X²-tX+L-d), so rank K<=r+4.

Q=J+dI-A² is symmetric binary, with row sums s-d*u_v-H_v, where s=N+d-d². Thus norm(Q)<=s=O(d), norm(F)<=norm(Q)+norm(A)=O(d), and norm(K)=O(d²). For bounded r, its nuclear norm is O(d²), sharper than the generic Frobenius bound. Its exact diagonal, already established by the signed leave ledger, is
    K_vv=N-d²-d*u_v-H_v+(1-t)q_v-u_v-L(1-u_v).
On every high-degree vertex u_v=1 this is <=-d/2 (since eta<=1, t>=3, H_v,q_v>=0). The sum of absolute diagonal entries is bounded by the nuclear norm; hence the number of high-degree vertices is O(d), or alpha=O(1/d).

## 2. Perron expansion through the second neighborhood term

Use normalized Euclidean norm ||f||_av=(mean f²)^(1/2). Write lambda for the Perron eigenvalue and a Perron eigenvector with mean one as w=1+z, so mean z=0. Let Pi be orthogonal projection onto the mean-zero subspace and B=Pi A Pi acting there. The codegree identity A²=J+dI-Q and norm(Q)<=s show that for every mean-zero y, ||Ay||² <=(d+s)||y||². Hence ||B||=O(sqrt(d)), and the largest absolute adjacency eigenvalue d+O(1) is unique for large d by the min-max principle for A².

Projection of the eigenvector equation gives
    (lambda I-B)z=u-alpha*1,
so ||z||_av=O(sqrt(alpha)/d). Its mean equation gives
    lambda=d+alpha+mean(u*z)=d+alpha+O(alpha/d).
The Neumann expansion to order two is justified in operator norm, since ||B||/lambda=O(d^(-1/2)). Replacing lambda by d in these two terms changes their av norm by O(alpha*sqrt(alpha)/d²). The tail has av norm O(sqrt(alpha)/d²). Therefore
    d²*z = d(u-alpha*1)+B(u-alpha*1)+o_av(1).
Exactly,
    B(u-alpha*1)=H-alpha(d*1+u)-alpha(1-alpha)*1,
because mean H=(d+1)alpha and mean A(u-alpha*1)=alpha(1-alpha). Since alpha=O(1/d), we get
    d²*z=d*u+H-2d*alpha*1+o_av(1).                       (1)

## 3. Cancellation of the global Perron shift on the diagonal

Let P be the quartic above and E the orthogonal Perron projector. Define R=P(A)-P(lambda)E. On all distinguished nonprincipal roots P vanishes. Each exceptional eigenvalue x has g=d-x² in [-s,d], by min-max on the mean-zero subspace; and P(x)=g²+O(d^(3/2)). Thus R differs from a PSD matrix by trace norm O(r*d^(3/2))=o(N). In particular the mean negative part of diag R tends to zero.

Since w has mean one, E_ii=(1+z_i)²/[N(1+mean z²)]. Define C=P(lambda)/[N(1+mean z²)]. Taylor expansion at d, using P'(d)/N=4d+O(1), lambda-d=alpha+O(alpha/d), and mean z²=O(alpha/d²), gives
    C=P(d)/N+4d*alpha+o(1)=d²+O(d).
Indeed the second derivative divided by N is O(1) on [d,d+1], and the normalization correction is O(alpha). In the expansion of C(1+z_i)², replacing C by d² in the linear term has mean absolute error O(d)||z||_av=O(sqrt(alpha)); the quadratic term has mean O(alpha). Using (1),
    P(lambda)E_ii = P(d)/N+2d*u_i+2H_i+o_L1(1),          (2)
where o_L1(1) means the mean absolute error tends to zero. In particular the potentially nonvanishing global correction 4d*alpha cancels exactly. Merely using a Frobenius-small difference between J/N and E would not justify this diagonal estimate.

The actual graph supplies (A⁴)_ii=deg(i)²+sum_{j~i}(deg(j)-1)=2d²-d+3d*u_i+H_i. Hence
    P(A)_ii=d²-2ad-2(a-1)q_i+(d+a²-3a+1)u_i+H_i.
Subtract (2) and use the exact polynomial division of the regular note:
    R_ii=d/2+eta-a²-1/4-2(a-1)q_i
          +(-d+a²-3a+1)u_i-H_i+o_L1(1).                (3)

The right hand side excluding the error is <=-d/2+O(1) on every high-degree vertex. The mean negative part of diag R is o(1), and the mean absolute error in (3) is o(1), so alpha*(d/2-O(1))=o(1). More quantitatively, the trace-norm replacement contributes O(r/sqrt(d)) to the mean negative part. In (1), the projected tail is O(sqrt(alpha)) in av norm; the omitted terms -alpha*u-alpha*(1-alpha) are O(alpha), and the principal Taylor and normalization errors in (2) are O(alpha) while its linear replacement error is O(sqrt(alpha)). Including the O(1/d) quotient error, (3) therefore has mean absolute error O(sqrt(alpha)+1/d). Since initially alpha=O(1/d), the inequality for the high-degree class yields
    d*alpha=O(d^(-1/2)), alpha=O(d^(-3/2)),
so the number of high-degree vertices is O(sqrt(d)). In particular d*alpha->0.
Moreover mean H=(d+1)alpha->0, and mean d*u=d*alpha->0. Thus (3) simplifies in mean absolute error to the regular residue law
    R_ii=d/2+eta-a²-1/4-2(a-1)q_i+o_L1(1).             (4)
Since q_i is even, all unperturbed terms belong to the same lattice modulo 4(a-1). In each selected congruence class, the supporting inequality ell>=L0-32 max(0,-ell) for lattice entries ell (L0=15/4,27/4,31/4) and the mean negative-part budget imply liminf tr R/N>=L0. The upper spectral bound is unchanged: limsup tr R/N<=9r/4 for bounded r (on each fixed-r subsequence). Thus a=3 is excluded in the claimed cases.

## 4. Irregular cubic trace for a=2

For a=2 and d/2+eta=0 mod4, if r<=2 the preceding residue forces two limiting exceptional g/d ratios x,y in [-3/2,1] with x²+y²>=15/4, so x³+y³<=-15/4.

Let Q_*=dI-A²+NE, commuting with A. We have ||J-NE||=O(d sqrt(alpha))=o(d) and rank<=2 from the Perron bound ||z||_av. Consequently ||Q-Q_*||=o(d) and the telescoping cube trace difference is o(d³) (each summand has bounded rank and norm o(d³)). The principal eigenvalue of Q_* is N+d-lambda²=s+o(1) because d*alpha->0.

Use the same exact H-polynomial remainder as in the regular note (here call it Hpoly to distinguish it from Au). The trace is now
    tr Hpoly(A)=-11Nd-10T-(7d+1)Nalpha,
with T=tr A³, while Hpoly(lambda)=Hpoly(d)+o(d³) and each exceptional Hpoly(x_e)=O(d²). The trace of (4), together with tr R/N=O(1), gives T/d³->1/4. Thus
    tr Q³/d³ -> 55/8+x³+y³ <=25/8.
For the lower bound, write Q=L0+D, where L0 is binary symmetric with zero diagonal and D=diag(1-u). Nonnegative entries and the trace expansion give
    tr Q³>=sum_i D_ii+3 sum_{i low}(L0²)_ii
            =N(1-alpha)+3 sum_{i low}(s-H_i-1).
As alpha->0 and mean H->0, its normalized liminf is at least 9/2. Contradiction. This completes the irregular extension.

## Verification scope

The proof is a mathematical argument through the graph capacity, norm estimates, exact spectral decomposition and mean absolute diagonal cancellation. Only the algebraic identities and scalar inequalities in accompanying Lean modules are kernel-checked. Small actual graph controls check the exact irregular degree and walk ledgers and projected mean identities; they do not realize growing bounded-r near-band spectra. No comprehensive external novelty claim or explicit irregular threshold.

## 5. Equality at rank three: exclusion by antipodal-free quarter-lattice support

For a=3 and d/2+eta=0 mod8 the diagonal residue lower bound is 27/4. If r<=3, it forces r=3 eventually along a hypothetical sequence and equality in the spectral cap: every exceptional g_j/d tends to -3/2 (the positive bound is 1). This equality is impossible, as follows. The same argument rules out any bounded positive exceptional rank for which all exceptional g_j/d tend to -3/2.

Let v_j be orthonormal exceptional adjacency eigenvectors, and put X_i=(g_j v_j(i))_j in R^r. The empirical mean squared norm is sum_j g_j²/N=O(1); pass to a fixed-r subsequence with weakly convergent empirical probability measures nu. Tightness follows from this bound. The exact spectral residual R differs from the Gram matrix (X_i dot X_j) by Frobenius norm O(r*d^(3/2))=o(N). We also know from (1) and d*alpha->0 that mean |d²*z_i|->0. Consequently for uniformly random ordered i,j,
    P(lambda)E_ij = C(1+z_i)(1+z_j)=P(d)/N+o_probability(1).
Here C-P(d)/N=4d*alpha+o(1)->0; on all but o(N) vertices d²*z_i is arbitrarily small, and the quadratic product then tends to zero. Since the entries of P(A) are integers and P(d)/N has fractional part tending to 1/4 (d is even), the bounded continuous distance of 1/4+X_i dot X_j to Z tends to zero in expectation. This follows from the Frobenius approximation and the preceding convergence in probability, since distance to Z is bounded by 1/2. Passing to the product weak limit gives, for every x,y in the support of nu,
    1/4+x dot y belongs to Z.
In particular ||x||² is congruent to 3/4 modulo 1; no support point is zero. Moreover the support contains no antipodal pair: if both x and -x belonged to it, the two required congruences for ||x||² and -||x||² would have sum 3/2 modulo 1, impossible.

Now the signless closed-leave energy for these vector coordinates is
    E_s=sum_ij Q_ij ||X_i+X_j||².
Column by column the exact identity gives
    E_s <= 2 sum_j (s+g_j) g_j² + 2 sum_j (sum_i g_j v_j(i))².
Every g_j/d->-3/2, so the first term is o(d³). The second term is O(d² alpha): indeed the squared projection of the all-ones vector onto all nonprincipal modes is O(N alpha/d²)=O(alpha), by the Perron estimate. Thus E_s=o(Nd).

For the opposite inequality choose a compact subset K of supp(nu) with nu(K)>0.9, e.g. intersection with a sufficiently large closed ball. Because K is antipodal-free, the continuous function ||x+y|| on K x K has a strictly positive minimum. There is a fixed open neighborhood U of K such that the same function on U x U is bounded below by a positive constant. By the open-set weak-convergence inequality at least 0.85N empirical coordinates belong to U eventually. The complement meets at most 0.30Ns ordered Q-weight (row cap and symmetry). Meanwhile sum_ij Q_ij=Ns-(2d+1)Nalpha=(3/2+o(1))Nd. Thus at least a positive fraction of Nd ordered Q-weight lies inside U x U, and contributes a fixed positive squared-sum cost. It follows E_s=Omega(Nd), contradiction.

This rules out rank three at residue zero. At residue one the strict residue lower bound already does so. For residues 6 and 7 mod8 the a=3 positive representatives are 19/4 and 23/4, both >9/2, excluding r<=2 directly. These are additional necessary spectral restrictions, not unrestricted forbidden-order results.
