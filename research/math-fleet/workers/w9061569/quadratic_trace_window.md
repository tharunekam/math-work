# Quadratic trace windows and reflection-compatible algebraic mass (G25)

Scope: new exact factor-level obstruction for C4-free minimum-degree witnesses with square degree. Builds on the norm inequality and reflection cancellation in square_factor_mass.md, not a repetition of mixed-sign mass. W103's regular-factor reduction and rounded-cut attribution are preserved. No root proof or universal forbidden-order claim.

## 1. Exact quadratic deficit

For real x,y, put a=x+y, c=(x^2+y^2)/2-d, z=(x-y)^2, U(x)=x^2-d. Write D_- for -2 sum x U(x)-sum U(x)^2. For a pair,

    D_-(x,y) = -2c(c+a) - a(a+2) z/2.

If x,y have opposite signs, z>=a^2. If a is integral and a != -1, then D_-(x,y)<=2: for a=0 it is nonpositive; for a=-2 it equals 2-2(c-1)^2; for a>=1 or a<=-3, a(a+2)>=1, so it is at most a^2/2-z/2<=0. This uses only the two roots and the integer trace of a monic quadratic. It holds even when d is not square.

For an irreducible monic mixed-sign quadratic f(X)=X^2+X-b, b is a positive integer. We have a=-1, c=b-d+1/2, z=4b+1. Thus with k=b-d,

    D_-(f) = 2d+1-2k(k-1).

For d=m^2, m a positive integer, positivity is possible only for 1-m<=k<=m: if k<=-m or k>=m+1, k(k-1)>=m(m+1), making the deficit <=1-2m. The endpoint b=d+m is reducible, since X^2+X-m(m+1)=(X-m)(X+m+1). Hence an irreducible quadratic with positive deficit must have

    d-m+1 <= b <= d+m-1.                            (window)

There are at most 2m-1 such integer polynomials. The upper bound on their pair deficit is 2d+1 because k(k-1)>=0 for integer k. All other mixed-sign quadratic factors contribute at most 2 per complete pair; this is independent of the magnitudes of their roots. The exact quadratic identity is the new strengthening over simply charging d per mixed-sign root.

## 2. Factor aggregation, cancellation and the principal root

Let A be a symmetric integer matrix of order N, d=m^2, and remove one largest eigenvalue lambda0. Define U(lambda)=lambda^2-d, T=sum lambda U(lambda), E=sum U(lambda)^2, R=sqrt(N E), and D=-2T-E over the remaining spectrum. Factor the characteristic polynomial over Q into monic irreducible integral factors. Let H count roots of mixed-sign factors of degree >=3, with multiplicity, in that list. Let M count roots of COMPLETE mixed-sign quadratic factors X^2+X-b in the window above. A mixed quadratic factor containing the removed eigenvalue may leave one incomplete pair; count that one root separately by epsilon<=1. Let B=H+M+epsilon.

For the complete one-sign factors, use the existing square factor norm proof: remove exact +/-m; if a one-sign irreducible factor of degree>1 contains lambda0, omit that root and write the product of distances from the signed integer m as P/h with P a positive integer and h=|lambda0-s m|; otherwise h=1. Then the one-sign contribution to D is <=6R-4d log(P/h). On the H+epsilon roots use -(U+lambda)^2+lambda^2<=lambda^2=d+U, giving <=d(H+epsilon)+R. On the M special roots use d+1/2 per root. On the remaining complete mixed-sign quadratic pairs use 2 per pair. These charges, the M/2 term and the ordinary mixed-quadratic root count together are <=N. Therefore

    d B >= -2T-E+4d log(P/h)-7R-N.                 (1)

There is a more informative weighted variant. Assign each root of a complete special quadratic f(X)=X^2+X-b the weight
    w_d(b)=max(0,d+1/2-(b-d)(b-d-1)).
Let W be the sum of those weights (only the window can contribute). The exact pair identity gives

    d(H+epsilon)+W >= -2T-E+4d log(P/h)-7R-N.      (2)

For a unique principal eigenvalue of largest absolute value, cancel all exact opposite-sign nonprincipal pairs by complete monic reflection-factor cancellation, as in the previous note. No incomplete mixed quadratic other than the possible principal conjugate is created. T is unchanged; E decreases by E_c, the energy of the canceled roots. Replace E by E-E_c, R by sqrt(N(E-E_c)), P by the remaining norm P_u, and count B,H,M,W after cancellation. Both inequalities remain true. In particular the cancellation can only strengthen the right-hand side through E_c and reduced R (the norm changes). If the principal eigenvalue is integral there is no incomplete mixed quadratic, epsilon=0.

## 3. The same window from the opposite shift

For the scalar U=lambda^2-d, put U'=(lambda+1)^2-d. An exact identity is
    2(lambda+1) U' - U'^2 = -2lambda U-U^2+2lambda+1.
Thus on the nonprincipal list
    2T'-E' = D+N-1-2lambda0.                        (3)
Apply the quadratic theorem to -(A+I) on the nonprincipal list (equivalently use the positive trace deficit on A+I); the omitted eigenvalue remains the one from the original principal direction. The one-sign norm proof does not require that the omitted eigenvalue is largest. A special quadratic of -(A+I) transforms BACK to precisely X^2+X-b in A, with the same b and same weight. Mixed signs of the shifted roots imply mixed signs in A for this trace -1 quadratic: roots are x>0 and -1-x, or conversely, since b>0. The separate reflection cancellations are lambda->-lambda and lambda->-2-lambda in the original spectrum. The trace -1 quadratic is invariant under the THIRD reflection lambda->-1-lambda, i.e. half-shift opposition. These are distinct operations; no claim that both previous cancellations remove the same pairs. Both (1) and (2) constrain the same window in A after their respective cancellations.

## 4. Graph consequences

For genuine simple C4-free minimum-degree d graphs at N=(d+j)^2+floor((d+j)/2)+eta, fixed j>=0, eta=0 or 1, use the already proved uniform estimates from square_factor_mass.md:
    E/(Nd)=beta-2alpha+O(1/d), T/(Nd)=rho-1+O(1/d),
where beta=(N-1-d(d-1))/d, alpha=mean degree surplus, rho=tr(A^3)/(Nd). Also E'/(Nd)=beta-2alpha+4rho+O(1/d), lambda0=d+O(1), R/(Nd),R'/(Nd)=O(d^(-1/2)), and the logarithmic principal denominator costs O(log d/N). Principal absolute uniqueness holds for A and A+I eventually by the leave row bound and min-max. For either separate reflection cancellation, (1) yields

    (H+M)/N >= 2(1-rho)-beta+2alpha
                + E_c/(Nd)+4 log(P_u)/N-O(d^(-1/2)).   (4)

H refers to the mixed-sign factors of degree >=3 for that shift, M to the SAME narrow quadratic window of the original A, after the corresponding cancellation. The possible incomplete pair is O(1/N). (2) similarly gives H/N+W/(Nd) at least the RHS. For triangle-free regular square-degree witnesses at the nearest bands, (4) forces at least (1/2-o(1))N roots in higher-degree mixed factors or these specific trace -1 quadratics; the previous result counted all mixed quadratic factors, regardless of their trace or norm. This excludes spectra made of one-sign factors, arbitrary symmetric mixed quadratics and mixed quadratics of integral trace other than -1, and trace -1 quadratics with constants outside the window, provided higher-degree mixed-factor multiplicity is o(N). It does not exclude arbitrary graphs.

For regular G, put F=L-A (signed distance matrix). On the orthogonal complement of 1, A^2+A=(d-1)I-F. Each of the M roots therefore contributes to the integer eigenvalue theta=d-1-b of F, in [-m,m-2]. For irregular G the corrected matrix C=L-A-diag(g-d)-J obeys A^2+A=(d-1)I-C on the full space. Consequently if H=o(N) along triangle-free nearest-band square-degree witnesses, at least (1/2-o(1))N eigenvalue multiplicities of F (regular) or C (irregular) lie in this interval of at most 2m-1 integers. Some one of them has multiplicity at least (1/4-o(1))d^(3/2) since N~d^2. For irregular graphs the extra 2alpha improves the bound; we used only alpha>=0. This is a large repeated integer eigenvalue requirement not present in the old mixed-factor theorem. Moreover the selected trace -1 quadratic sectors cancel completely under half-shift reflection. The weighted version charges each such F or C root a factor max(0,1+3/(4d)-(theta+3/2)^2/d) in W/(d); thus the exact defect also constrains how far those integer eigenvalues lie from -3/2.

## 5. Finite regular theorem, both nearest bands and both reflections

Let regular G have d=m^2>=10000, N=d^2+floor(d/2)+eta, eta=0 or 1, and tau=tr(A^3)<=Nd/10. Its principal eigenvalue is d and unique in absolute value by the nonprincipal bound |lambda|^2<=d-1+k, k=N-1-d(d-1). The same holds for A+I. E=N(k+1)-(k+1)^2<=1.501 Nd and T=tau-d^3+d^2<=-0.899 Nd, giving D>=0.297 Nd. Since lambda0=d and N-1>=2d, (3) gives 2T'-E'>=D. Direct expansion gives
    E'=E+4tau-4d^3+4Nd-2d^2-2d+N-1
       <= E+4tau+N+2d <=1.9012 Nd.
Hence R,R'<=0.0138 Nd, since 1.9012<1.38^2 and m>=100. Also N<=Nd/10000. Cancellation only increases D and decreases R in either shift, and P_u>=1, h=1. Substitution in (1) gives
    d(H+M) >= (0.297-7*0.0138-0.0001)Nd
            =0.2003 Nd > Nd/5.
Thus H+M>=N/5 separately after either cancellation. If no factor of degree>=3 occurs in A, M>=N/5 and some integer eigenvalue of F in [-m,m-2] has multiplicity at least N/[5(2m-1)]. Equivalently the total multiplicity in that interval plus the higher-degree mixed mass must be at least N/5, which can be used as a finite exclusion test.

## Scope

The pair identity, sign/trace case split, integer-window exclusion, exact shift identity and finite arithmetic are in QuadraticTraceWindow.lean. Full polynomial factorization, graph extraction, norm aggregation and asymptotic analysis are mathematical. No large Ramsey-band realizations, universal nonexistence, or comprehensive novelty claim. A separate exact audit checks genuine small C4-free graph polynomials, synthetic irreducibles, both reflections, and integer windows; synthetic spectra are not graph realizations.
