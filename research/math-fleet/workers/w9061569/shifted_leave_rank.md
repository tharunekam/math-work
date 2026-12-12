# Shifted leave rank and positive inertia at half-integral near-square bands

W9061569, G23, December 12 2026. Auxiliary graph-level theorem, not a canonical root proof. This addresses high multiplicity in connected or disconnected leaves of arbitrary original degree distribution. No twin, clique-packing or homogeneous-component hypothesis. Preserve W103 attribution for the earlier rounded indicator cuts; none is used in the following extraction. The spectral inequality is elementary and external novelty is not asserted.

## Exact finite inequality

Let G be simple C4-free, on n vertices, with adjacency A, original degrees g_i, minimum d, maximum D, and leave adjacency L (distinct pairs with no common original neighbor). Write ell_i = row sum of L and D_G = diag(g_i). Thus A^2 = D_G-I+J-L. For an integer t>=1 put B_t=L+tI, a=D+t-1, S=max(a,max_i(ell_i+t)), R=rank_R B_t, p=positive inertia of B_t, q=negative inertia. Put F=sum_i |ell_i-t(D-1)|.

The following exact necessary bounds hold:
    F <= S(a R - t n)+2S(S-a),
    F <= a(a p - t n)+S^2 q+(S^2-a^2),
    F <= (a+S)(a p - t n)+S(S-a)+(S^2-a^2).

Proof: B_t is symmetric nonnegative, so each eigenvalue lambda has absolute value <= S (row-sum norm). On the sum-zero hyperplane, x^T B_t x <= a||x||^2 by A^2 positive semidefinite and D_G<=DI. Therefore at most one eigenvalue exceeds a, by the dimension of the intersection of any two-dimensional subspace with that hyperplane. Diagonal entries of B_t^2-a B_t are exactly ell_i+t^2-at=ell_i-t(D-1). In an orthonormal eigenbasis, its diagonal is a convex combination of the eigenvalues lambda(lambda-a), with coefficients squared eigenvector coordinates. Sum absolute diagonal <= sum |lambda(lambda-a)| since each column has squared norm one. Zero eigenvalues contribute zero. For a nonzero lambda<=a, |lambda(lambda-a)| <= S(a-lambda). For the possible exceptional lambda>a, the difference from S(a-lambda) is (lambda+S)(lambda-a)<=2S(S-a). Summing over the R nonzero eigenvalues and using tr B_t=tn gives the first bound.

For the other bounds, let V=sum of -lambda over negative lambda and W=sum lambda^2 over negative lambda. Each positive lambda<=a contributes at most a(a-lambda); an exceptional one adds at most S^2-a^2. Negative eigenvalues contribute W+aV. Since the positive sum is tn+V, cancellation yields F<=a(ap-tn)+W+(S^2-a^2). W<=S^2 q proves the second bound. Also V<=ap-tn+(S-a), from the upper bound on positive eigenvalues, and W<=SV, proving the third bound. These inequalities use no assumption about connectedness or degree regularity.

## Uniform integral dispersion

For any finite integer-valued random variable Z, with mean m, E|Z+m-1/2| >= 3/8. In fact, Jensen gives E|Z+m-1/2| >= |2m-1/2|, which is at least 1/2 when m is outside [0,1/2]. Otherwise put u=1/2-m in [0,1/2]. For every integer z the chord bound |z-u| >= u+(1-2u)z follows by splitting at z<=0 or z>=1. Taking means gives E|Z+m-1/2| >= 1/2-m+2m^2 = 3/8+2(m-1/4)^2. Equality is possible for Z supported on 0,1 with probabilities 3/4,1/4. For any half-integer c, the same lower bound E|Z+m-c|>=3/8 follows by integer translation if c=2k+1/2, and by reflection Z' = k+1-Z if c=2k+3/2.

## Actual degree-surplus extraction and finite error

Set r_i=g_i-d, H=D-d, mu=mean(r_i), x=r-mu*1, sigma^2=mean(x_i^2). Each neighbor pair is counted at most once in A^2; consequently ell_i=n-1-sum_{u~i}(g_u-1). Put b_d=1+(n-d^2)/d and S_1=max(D,max_i(ell_i+1)). Then exactly
    ell_i-t(D-1)=d(b_d-t-r_i-mu)+(1-mu)r_i-(A x)_i-tH+(t-1).
The same square identity gives ||A x||^2<= (D+S_1)||x||^2 since sum x=0. Cauchy-Schwarz bounds sum |(Ax)_i| <= n sqrt((D+S_1)sigma^2). Also sigma^2<=H^2/4, by r_i^2<=Hr_i and mu(H-mu)<=H^2/4.

For any half-integer b, and integer t>=1, the dispersion result gives the following finite bound (all terms specified by graph data):
    F/n >= 3d/8 - |d(b_d-b)| - H(H+1) - tH - (t-1)
                 - sqrt((D+S_1)sigma^2).
This follows by the triangle inequality, 0<=r_i,mu<=H, and |1-mu|<=H+1. This conservative bound may be negative at small degrees, but is nontrivial asymptotically. For regular graphs no errors are necessary: F=n|n-1-d(d-1)-t(d-1)|.

## Fixed-offset Ramsey-scale consequence

Fix j>=0, eta in {0,1}, t>=1 integral, and take
    n=(d+j)^2+floor((d+j)/2)+eta.
Let b=2j+3/2. Here b_d=b+O_j(1/d). For d>=2 every vertex satisfies (d-1)g_i<=n-1; hence H=O_j(1). Also ell_i+1<=n-d(d-1)=bd+O_j(1). Therefore a/d->1, S/d<=b+o(1), sigma^2=O_j(1) and F >= (3/8-o(1))nd. (All asymptotic assertions apply to any sequence of actual witnesses.) Substitution into the exact finite rank inequality, with n/d^2->1, gives
    liminf rank(L+tI)/d >= t+3/(8b).
The positive-inertia bound gives
    liminf p/d >= t+3/(8(1+b)).
The second inequality also yields the tradeoff
    liminf [(p/d-t)+b^2 q/d] >= 3/8.
For rigor with a possibly unbounded p/d or q/d, pass to a subsequence where the relevant left side is bounded, otherwise the lower bound is automatic. For the rank bound, equivalently rearrange exactly R >= tn/a+F/(Sa)-2(S-a)/a, so no subsequence issue. For t=1,j=0 the rank coefficient is 5/4 and the positive-inertia coefficient 23/20. Thus an irregular as well as a regular witness on n=d^2+floor(d/2)+eta has multiplicity of leave eigenvalue -1 at most n-(5/4-o(1))d. For t fixed the same holds for every negative integer leave eigenvalue -t with coefficient t+3/(8b). The regular case has F/(nd)->|b-t|, so replace 3/8 by |b-t| (always at least 1/2); t=1,j=0 gives rank at least (4/3-o(1))d. On a regular witness the constant line has positive B_t eigenvalue, and on its orthogonal complement A^2=(d+t-1)I-B_t, so the joint multiplicity of the original adjacency eigenvalues +/-sqrt(d+t-1) equals n-rank(B_t) for sufficiently large d.

Sharpness of the constants for graphs is not claimed. The integral dispersion constant is exactly sharp for scalar distributions. The finite spectral bound alone uses only PSD and the leave row sums; the new near-band conclusion also uses actual original graph degree mixing, not merely a prescribed regular Gram matrix. No claim of separation from every prior condition. This excludes high-multiplicity witness families, not arbitrary graphs, and does not prove the universal forbidden orders or the Erdős 552(ii) root.

## Explicit nearest-band finite threshold

For j=0, t=1 and d>=1024, we can remove asymptotic notation:
    5 rank(L+I) >= 6d,       10 n_+(L+I) >= 11d.
Indeed n=d^2+floor(d/2)+eta and (d-1)D<=n-1 give D<=d+1, so H<=1. Here S=S_1<=3d/2+1. The offset error is at most 1, and the remaining finite error is at most 3+sqrt((D+S)/4). For d>=1024, 4+sqrt((5d/2+2)/4)<=d/24: use d/24-4>=d/32 and (5d/2+2)<=d^2/256. Consequently F>=nd/3. The elementary inequalities SD<=8d^2/5, S<=2D, D(D+S)<=8d^2/3 and n/D>=d-1 give
    R >= n/D+F/(SD)-2(S-D)/D >= 29d/24-3 >= 6d/5.
For the positive inertia bound, the correction S(S-D)+(S^2-D^2) is at most 8d^2 and D(D+S)>=d^2. Thus
    p >= n/D+(F-S(S-D)-(S^2-D^2))/(D(D+S))
      >= d-1+d/8-8 >= 11d/10.
The threshold d>=1024 is sufficient, not optimized.

The exact rational audit was executed twice with byte-identical output. 124 small actual graph instances plus 12 finite-field instances (48 shifts), 792 rank/inertia ledgers, 102 connected small leaves, 85 nonzero nullities, 230 nonzero negative inertia ledgers, 342 strict integer-rounded improvements over the simple trace-only rank bound, and 6164 explicit threshold arithmetic profiles passed. 3570 arbitrary integer distribution checks include 10 exact sharp controls. The finite-field computations used exact character blocks and rational congruence, not numerical eigensolver thresholds. Both archived audit blobs match the executed local files:
* erdos552_shifted_leave_rank_audit.py SHA256 56639d43ee519a83f509e6fd9743c20a00e74e84d42d09670eccf0d671715ad4; Git ca78f57eedaf84d6b07bc233fb2824a0cabfaf2f
* erdos552_shifted_leave_rank_audit.json SHA256 d468fb9eacb42215cb830b97b7b5a4faab627588ec4980ec2b0938ca31f746b9; Git 200c33367ca032b0939fc52351a5d1ea5ecf57a5

A genuine min-degree-two irregular control on six vertices with edges (0,2),(0,5),(1,2),(1,3),(2,3),(3,4),(4,5) has D=3, and L+I inertia (4 positive,1 negative,1 zero). No large actual near-band rank extremizer is claimed.

## Verification scope

ShiftedLeaveRank.lean formalizes the integer chord, normalized weighted integral dispersion, the scalar eigenvalue cost and exceptional correction, absolute diagonal estimate and finite spectral summation. The extraction using actual adjacency, the spectral theorem and asymptotic bound is mathematical, not an end-to-end Lean graph theorem. Exact checker receipt and independent finite arithmetic/graph audit are tracked separately.
