# Partial-coverage close-pair theorem (research only)

Let A,B be disjoint n-point Gaussian integer sets in disks of radii R_A,R_B. Let L be a nonempty alphabet of positive squarefree products of split rational primes. An edge is covered iff some d in L divides N(a-b). Write E for the number of covered ordered cross pairs, eta=E/n²>0, and W=max omega(lcm(d,e)). Assume eta*n>=16. Then

    eta² n / 4 <= |L|² 2^W (1+16 sqrt(2) R_A R_B/(d_min sqrt(eta*n)))².

In particular if d_min>=c R_A R_B/sqrt(n) with fixed c>0, then eta³ n <= 4(1+16 sqrt(2)/c)² |L|² 2^W. At polynomial divisor height, a subpolynomial alphabet, or |L|<=n^(1/2-delta) for fixed delta>0, cannot cover a positive fraction of all cross pairs at this threshold. This extends the previous complete-coverage theorem to arbitrary partial graphs; it is not a bound on the number of distinct distances without the coverage hypothesis.

## Spatial wedge lemma (no arithmetic)

Enclose A in its axis-aligned square of side 2R_A, and partition into k² equal squares, k=floor(sqrt(eta*n/4)). Boundary points are assigned to exactly one square. Split each square's A points into groups of size at most M=ceil(4/eta). The number G of nonempty groups is <=k²+n/M<=eta*n/2. Every pair of points in one group has squared separation <=8R_A²/k²<=128R_A²/(eta*n), since k>=sqrt(eta*n)/4.

For b in B and group g, let s_bg be its covered degree into g. Sum s_bg=E. Cauchy gives S=sum s_bg² >= E²/(nG) >=2E. The ordered wedge count S-E is thus >=E. There are at most (M-1)n ordered distinct pairs of A points in common groups. Hence some such pair a,a' has >=E/((M-1)n)>=eta² n/4 common covered neighbors. Its squared norm is positive and at most 128R_A²/(eta*n). This argument does not assume an even spatial distribution, nor that the globally closest pair has a large common neighborhood.

## Arithmetic step

For each common neighbor b choose d,e in L dividing N(a-b),N(a'-b). As proved in the previous generation's COMMON-NEIGHBOR-COVER.md, simultaneous constraints for fixed d,e lie in at most 2^omega(lcm(d,e)) Gaussian ideal cosets, each of index I=de/gcd(d,e,N(a-a')). The cosets have separation sqrt(I), so each meets the B disk in at most (1+2R_B/sqrt(I))² points. Since gcd<=N(a-a') and de>=d_min², sum over ordered d,e gives the displayed bound. With d_min>=c R_A R_B/sqrt(n) and eta<=1, the square factor is <=(1+16 sqrt(2)/c)²/eta. Multiply by 4 eta to get the stated cubic-density inequality. For eta*n<16, eta<16/n already. Polynomial divisor height implies 2^W=n^o(1) by the factorial lower bound on the product of W distinct primes. No assumption that a CRT period fits the physical disk is made.

## Self-review and limits

The group-count inequality uses ceil(s/M)<=1+s/M only for nonempty cells. Cauchy includes zero degrees. Wedge pairs are ordered, so no missing factor of two. The disk estimate needs distinct points and the positive norm of a-a'; both hold. For eta=1 this has worse constants than the closest-pair result, but handles eta<1. A divisor family may overlap; the union bound is still valid. This is a same-worker review, not independent human review. New standalone Lean algebra is uncompiled. No claim about the root or unrestricted palettes.
