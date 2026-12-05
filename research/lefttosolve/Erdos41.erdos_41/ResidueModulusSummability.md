# Simultaneous residue-energy summability across moduli

This is a general necessary condition for a positive-upper-cubic-density integer B3 set, strengthening the single-modulus little-o conclusion in ResidueGrowth.md. It does not require any digit grammar, regular spacing, modular B3 assumption or lower density. It is a written proof, not a kernel-certified theorem.

Let A be such a set, R(q)=|A mod q|, and suppose |A intersect [0,N_j]| >= c N_j^(1/3) along N_j tending to infinity. Then:

* Sum over q>=2 of (1/R(q)-1/q)^2 <= 6(6/c^3-1).
* For any sequence of integer moduli q_j>=2 with q_(j+1)>=4 q_j, Sum_j q_j(1/R(q_j)-1/q_j)^2 <= 3(6/c^3-1). In particular this sum is finite along every geometric tower (split into finitely many 4-separated subsequences if necessary).
* Sum over all prime powers q>=2 of q(1/R(q)-1/q)^2 <= 6(6/c^3-1).
* For any family of pairwise coprime moduli q>=2, the sharper bound Sum_q (q/R(q)-1)^2/(q-1) <= 6/c^3-1 holds.

In particular the primes for which R(p)<=(1-epsilon)p have convergent reciprocal sum for each fixed 0<epsilon<1. Almost all primes in reciprocal-weighted density must therefore have almost full residue support. Also Sum_k b^k/R(b^k)^2 is finite for any integer b>=2. The latter rules out R(b^k)=O(b^(k/2) sqrt(k)) along the entire tower, a strengthening over R(q)/sqrt(q)->infinity. Sparse exceptional levels can remain. No claim that the unrestricted root forces a deficient residue support is made.

## Finite Hilbert-space estimate, allowing arbitrary coset centers

Take L divisible by every modulus under consideration. Equip Z/L with uniform measure. Let g>=0 with mean 1, E=||g||_2^2. For any modulus q|L choose any residue t_q and put h_q=1_{x=t_q mod q}-1/q. Then <g-1,h_q>=v_q(t_q)-1/q where v_q(t)=E_x[g(x)1_{x=t mod q}].

The CRT gives intersection mass either 0 (if the two congruences are incompatible) or gcd(q,r)/(qr). Thus

    |<h_q,h_r>| <= gcd(q,r)/(qr).

For a finite family of distinct q, use the Schur weights w_q=1/sqrt(q). Its Gram absolute row sum weighted by w_r is at most

    sum_(r>=1) gcd(q,r)/(q r^(3/2))
    = zeta(3/2)/q * sum_(d|q) phi(d)/d^(3/2)
    <= 3/q * sum_(d=1)^q d^(-1/2)
    <= 6/sqrt(q).

Here gcd(q,r)=sum_(d|q,d|r) phi(d), zeta(3/2)<=1+integral_1^infty t^(-3/2)dt=3, and the decreasing-function integral estimate gives sum_(d<=q) d^(-1/2)<=2sqrt(q). The symmetric nonnegative Gram majorant consequently has norm at most 6: for real coefficients a_q, use 2|a_q a_r|<=a_q^2 w_r/w_q+a_r^2 w_q/w_r and sum. This bounds the squared norm of sum a_q h_q by 6 sum a_q^2. Taking a_q=<g-1,h_q> and applying Cauchy-Schwarz proves Sum_q |v_q(t_q)-1/q|^2<=6(E-1).

For the weighted lacunary assertion instead use H_q=sqrt(q)h_q. Its absolute Gram entries are bounded by sqrt(min(q,r)/max(q,r)). If consecutive moduli grow by at least 4, the absolute row sum is at most 1+2 sum_(j>=1) 2^(-j)=3. The same synthesis/analysis argument bounds Sum_q q|v_q(t_q)-1/q|^2 by 3(E-1). No divisibility between successive moduli is necessary.

For all prime powers simultaneously, distinct prime bases have coprime moduli, hence centered Gram entries zero by CRT. Within each fixed prime tower, the absolute row sum for H_q is at most 1+2 sum_(j>=1) 2^(-j/2)=3+2sqrt(2)<6. This proves the prime-power assertion. Finally for pairwise coprime moduli, the h_q are mutually orthogonal, with norm squared (q-1)/q^2, so ordinary Bessel gives Sum_q q^2|v_q(t_q)-1/q|^2/(q-1)<=E-1.

These statements are purely finite, uniform in the common multiple L, and allow arbitrary centers t_q even when the cosets are not nested. They apply to any nonnegative mean-one g on the finite quotient, not just to difference distributions.

## Transfer to critical prefixes, then to all moduli

Use the compatible residue probability vectors p_q from a single diagonal subsequence of the empirical measures on A intersect [0,N_j] as in ResidueGrowth.md. Their difference distributions v_q=p_q*reflected(p_q) are compatible and the signed-triple multiplicity count there proves E_L=L sum_t v_L(t)^2<=6/c^3 for every fixed L. In brief, an ordered reduced signed triple x+y-z has at most two representations for each integer output. Given a fourth element its congruence class admits at most 3N/L+1 integer outputs. The cases z=x or z=y contribute at most 2/m of the probability for m prefix elements. This proves E_L<=6N/m^3+2L/m^3+2L/m before the limit. Use g=L v_L in the finite estimates above. For every finite collection of moduli their lcm is finite and the same constant applies. Passing through finite collections proves each infinite sum assertion. Since v_q(0)=sum_r p_q(r)^2>=1/R(q)>=1/q by Cauchy-Schwarz, choose t_q=0 and replace the nonnegative centered term by 1/R(q)-1/q.

For the geometric tower claim, adding the summable series Sum 1/b^k and using (u+v)^2<=2u^2+2v^2 removes the centered correction. If R(b^k)<=C b^(k/2) sqrt(k) for every sufficiently large k, the series would dominate C^(-2) times the harmonic series. For the prime claim, p/R(p)-1 >= epsilon/(1-epsilon) on the indicated primes; Bessel then bounds the sum of their reciprocals. Euler's divergence of the reciprocal prime series establishes the weighted-density interpretation.

The finite version is also directly usable on a single prefix P of size m in [0,N] when L is not too large. With empirical p_L and v_L, the sharper diagonal count gives E_L <= 6N/m^3+2L/m^3+(2sqrt(L)/m)sqrt(E_L), as shown in ResidueGrowth.md. If m>=c N^(1/3) and L<=m^2 then sqrt(E_L)<=1+sqrt(3+6/c^3). The finite Hilbert bounds therefore control all divisors of such an L simultaneously with constants depending only on c. No assertion is made that this finite version extends uniformly to lcm's exceeding the prefix scale; that is why the fixed-modulus compatible limit is needed for the infinite version.

## Scope, audit and next obstruction

Unlike the prior pointwise residue-support growth result, the summability bounds charge repeated deficiencies across unrelated coprime moduli and across arbitrarily separated scales. In particular a critical counterexample cannot be built inside an integer set missing a fixed proportion of residues at a reciprocal-divergent family of primes. Full support, e.g. compatible Haar residue laws, trivially passes these constraints. The stationary real-tangent and continuum countermodel therefore still prevent inference of the exact root without a new linkage between residue support and spatial structure.

Independent finite arithmetic sanity check: 280 weighted integer histograms on cyclic groups of orders 60,120,360,420,840,1260,2520; 7,400 modulus/coset checks, all three Gram bounds passed using integer cross-multiplication, including random nonzero coset centers. The analytic Schur estimate and limiting step are written proofs only.

Branch inspection before work: d4c0288953d0ac663dacf45b628adb48205f058d (concurrent power-kernel work preserved); official desk brief still has open exact root and zero active desk agents. Depth-15 run 47496292885 and independent strict run 47499924933 now both report completed/success via GitHub Actions. The four committed first-run range receipts and aggregate agree on contiguous hosted coverage [80,38690), with the first 80 seeds from the local checkpoint. The upper witness run 47510630714 reports completed/success and the committed receipt shows the upstream NtupleCondition proof. These remain separate from the computational global lower bound. No search was rerun. Latest observed research CI 47518674696 was pending after several canceled superseded runs; no new kernel claim here.
