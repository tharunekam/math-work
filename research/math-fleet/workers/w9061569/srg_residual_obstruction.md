# Simultaneous quantitative strongly-regular leave defect

Mathematical proof; not the Ramsey root and not a claim that all witnesses are excluded. G23 continuation after SRG affine checkpoint 13a8dc17bd44be4cf2ce3a564148cc1d7c237bf3.

Let m = 2 mod 6, N=m^2+m/2+1, fix j>=0, d=m-j, a=4j+3 and assume d>=8a^5. Let G be any simple C4-free graph of minimum degree d, L its leave, D its maximum original degree, and k=N-1-d(d-1). Then 2k=ad+c where c=(a-1)(a-3)/8 is a nonnegative integer. Write ell_i=deg_L(i), t_i=k-ell_i>=0, T=sum t_i, and S=sum(deg_G(i)-d). For any nonnegative integers lambda,mu define the ordered off-diagonal common-neighbor discrepancy
  E=sum_{i != h} |(L^2)_{ih}-lambda L_{ih}-mu(1-L_{ih})|.
We prove the uniform bound
  E+3kT >= Nk/(2a^2).
Consequently regular witnesses have E >= Nk/(2a^2), and every irregular witness with S<=N/(36a^2 d) has E >= Nk/(4a^2). These are order d^3 discrepancies for each fixed j. Integer squared residuals are at least their absolute values, so the same bounds hold for squared residuals with the same T correction. For every fixed J all these inequalities hold simultaneously for 0<=j<=J at all sufficiently large m=2 mod 6. No exact SRG eigenvalue assumption, clique packing, or twin hypothesis. This selected progression does not include the previous N=4000 survivor.

## Arithmetic row-defect gap

Let delta=k(k-lambda-1)-mu*d(d-1). For every mu>=1 we show 2a^2 |delta| >= k (lambda>=0).
Put Q=ad-a-c. The two identities are
  a^2 d(d-1)=2k Q+c(c+a),
  a^2 delta=k[a^2(k-lambda-1)-2mu Q]-mu c(c+a).
The residue 8Q=a(8d-4-a)-3 gives gcd(a^2,2Q)<=3: every common prime divides a and 3, since a is odd. When 3 divides a, j is divisible by 3, so d=m-j=2 mod 3; then 8d-4-a=0 mod 3, and 8Q=-3 mod 9. Hence the common 3-adic valuation is at most one. This works for every j on the same progression, including c=0 at j=0.

If 1<=mu<a^2/3 then the bracket z is nonzero (otherwise a^2 divides 2mu Q and hence a^2 divides 3mu). Also c<=a^2, c+a<=2a^2, and mu<=a^2, so mu c(c+a)<=2a^6<=k/2 by d>=8a^5 and k>=ad/2. The integer |z|>=1 implies the claimed bound by triangle inequality.
If mu>=a^2/3, use d>=24a, d>=24, 2k<=a(d+a)<=(25/24)ad and d-1>=(23/24)d. Since 625/2304<23/72, k^2<=(a^2/3)d(d-1)<=mu d(d-1), so delta<=-k. If mu=0 and lambda!=k-1, |delta|>=k.

## Graph extraction and irregular correction

For every v, its leave degree is N-1-sum_{u in N_G(v)}(deg_G(u)-1), by distinct two-walk endpoints. Thus t_v=(d-1)(g_v-d)+sum_{u in N_G(v)}(g_u-d), so 0<=T<= (d-1+D)S<=3dS. Here D(d-1)<=N-1 gives D<=d+2a using k<=ad and d>=2. For fixed v, the off-diagonal row residual before taking absolute values equals
  delta-(k-1-lambda+mu)t_v-sum_{w in N_L(v)}t_w.
This follows by summing (L^2)_{vh} off the diagonal, which equals sum_{w in N_L(v)}(ell_w-1). Clamp lambda,mu to [0,k] without increasing the actual discrepancy, since all common-neighbor counts are at most k. On this interval |k-1-lambda+mu|<=2k, and sum_v sum_{w in N_L(v)}t_w<=kT. Therefore E+3kT>=N|delta| for the clamped template. This proves the result except mu=0,lambda=k-1.

For that case A^2=diag(g)-I+J-L implies at most one eigenvalue of L exceeds D-1 (restriction to 1-perp and min-max), and every eigenvalue is at most k by the row sums. Since tr L^2=sum ell<=Nk, tr L^3<=k^3+(D-1)Nk (bound the largest separately and use x^3<=(D-1)x^2 for the rest). On adjacent pairs all common-neighbor counts are <=k-1. Thus
  E+(k-1)T >= (k-1)Nk-tr L^3
              >= Nk[(k-D)-k^2/N] >= Nk.
Indeed k>=3d/2, D<=d+2a, k-D>=d/4, N>=d^2, k<=ad, and d/4>=a^2+1. This proves the bound for all templates. Finally if S<=N/(36a^2 d), 3kT<=9kdS<=Nk/(4a^2).

## Remaining N=4000 parameter candidate, and finite trace filter

For a regular graph whose leave has two restricted integral eigenvalues r,-s with multiplicities f,g, A^2 on the corresponding rational eigenspaces has scalar eigenvalues d-1-r,d-1+s. If either scalar is positive nonsquare, the two conjugate square roots must occur equally often (rational characteristic polynomial), so that multiplicity must be even and its contribution to every odd trace is zero. For a square q=b^2, the trace contribution is b*x with x in {-multiplicity,-multiplicity+2,...,multiplicity}; the cube trace contribution is b^3*x. For q=0 the contributions are zero. Require tr A=0 and 0<=tr A^3<=N(d-(d mod 2)), divisible by 6. Upper bound follows because N_G(v) induces a matching. The exact audit applies this filter to the previous 13 finite parameter profiles (j=0..8,d<=500) and excludes 9; it does not give completeness beyond that original finite range. Four survive (d,j)=(3,0),(63,0),(22,1),(40,2). Petersen and Hoffman-Singleton are actual positive controls.

In the N=4000 case, original degree 63, leave (93,8,2) spectrum 13^1395,(-7)^2604, the original eigenvalues are 63, +/-7, +/-sqrt(69). The irrational multiplicities are both 1302; the +/-7 multiplicities are 693 and 702 by trace zero. Thus tr A^3=246960 and there are exactly 41160 triangles. Let B be the graph of original edges in no triangle; for every vertex b_v=d-triangle-neighbor count, so b_v is positive odd, and sum b_v=Nd-tr A^3=5040. There are exactly 2520 edges of B and total surplus above degree one is 1040. At most 520 vertices have degree >1, hence at least 3480 degree-one vertices. If h is the number with degree >1 and i counts isolated two-vertex components in B, the number of low vertices adjacent to high ones is <=sum_high b_v=h+1040, so 2i>=4000-2h-1040>=1920. At least 960 isolated B edges are forced. This is NOT an exclusion of the N=4000 profile; B is a subgraph of the leave, not the full leave.

## Audit and verification boundary

Local exact Python audit erdos552_srg_residual_audit.py SHA256 cfb84cc0b6f80f21f343eaaf6c54616b3f4ab7b207669b52d179ee08c64e6c7b; JSON SHA256 ffae8bacb62e305f030598fed21a8e7892950fd48971b4764b536484f9ee2cc8. Two executions byte-identical. 197 genuine C4-free graphs, 11 regular graphs, 204 regular row profiles, 476 general row profiles including 432 irregular, 10 all-odd controls (2 tight positive-surplus, 5 positive matching bound), 505 simultaneous arithmetic orders and 13595 template checks, 13 trace profiles/9 excluded. 17 actual exact SRG profiles serve as controls outside the large-degree hypotheses. Seven arithmetic auxiliary Lean declarations in regular/SRGResidual.lean; strict check required separately. Full graph extraction, gcd argument, spectral trace filter and quantitative theorem are mathematical proofs, not yet end-to-end Lean. No prize filing.
