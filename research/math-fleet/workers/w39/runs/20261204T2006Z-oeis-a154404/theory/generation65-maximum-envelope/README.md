# Maximum singular-weight envelope and polynomial-period filtering

W39 generation 65, December 11, 2026 UTC. This strengthens the simultaneous protection theorem at [generation 64](https://github.com/tharunekam/math-work/commit/c046a0cfe7d5ca8bbf7369faaa67941b43a299c6), which depends on the earlier fixed-prefix theorem [7bb616d87effcf0616e0467b2e0e0d88d749baed](https://github.com/tharunekam/math-work/commit/7bb616d87effcf0616e0467b2e0e0d88d749baed), the uniform moment/sieve proof [4d57ef450ac90f1154b185a33119b0a139c971ec](https://github.com/tharunekam/math-work/commit/4d57ef450ac90f1154b185a33119b0a139c971ec), the odd-index and weighted-index proofs [9aacd4c2a503a5d3308e454f8d26bbc32fcf07a3](https://github.com/tharunekam/math-work/commit/9aacd4c2a503a5d3308e454f8d26bbc32fcf07a3) and [fef8aca00a0ab16f4b160afbc6fa0b9628482e15](https://github.com/tharunekam/math-work/commit/fef8aca00a0ab16f4b160afbc6fa0b9628482e15), and exceptional-conductor avoidance [8018ee623592ef9d0e2e542a78578a81a716e56f](https://github.com/tharunekam/math-work/commit/8018ee623592ef9d0e2e542a78578a81a716e56f). Use exactly the registered indices s>=2, t>=1 and odd prime. This is a written analytical deduction, not a Lean certificate or a full solution. Independent external review remains outstanding.

## Statement

Let U=log log X, Z=log U. For every fixed positive delta and positive integer A0, put b=min(delta/4,1/16). There exist absolute positive constants c,K depending only on A0 (and a sufficiently large X threshold allowed to depend on delta,A0) such that whenever

    1 <= T <= c Z,      1 <= r <= (log X)^(b exp(-K T)/12),

and r distinct pairs (s_i,t_i) are prescribed, with s_i>=4T+4, 1<=t_i<=T, F_(s_i)<=X^(1/4), there is a SINGLE odd squarefree modulus M and residue a mod M, with log(2M)<=(log X)^delta and also log(2M)<=(log X)^(1/8), with these properties.

* For every i separately, on the parity refinement n = h_i+1 (mod 2), h_i=F_(s_i)+C_(t_i), at least

      (1-O(U^(-A0))) X/(2 phi(2M) log X)

  integers in [X/2,X], n=a (mod M), have exactly one indexed registered representation within the first T Catalan rows, and its shift is h_i. The constant in O is uniform over the prescribed family. In particular the count is at least c1 X exp(-(log X)^delta)/log X for large X. Different i give disjoint target sets.
* On either parity refinement, the relative fraction of all progression members in [X/2,X] having ANY registered representation within the first T rows is O(U^(-A0)). Thus almost every member of both parity refinements is prefix-free, while almost every prime translate of each separately protected shift is unique in the prefix.

For fixed T, the permitted number of arbitrary protected pairs is a positive power of log X, instead of a positive power of log log X in generation 64. For growing T<=cZ it remains at least exp(U^gamma) for some fixed gamma>0, for sufficiently large X. The count statement is not a claim about witnesses beyond T. In particular prefix-free targets are NOT full counterexamples.

A second regime preserves the larger prefix scale: for any fixed 0<alpha<1 there is c_alpha>0 (depending also on A0) such that the same conclusions hold, with every O(U^(-A0)) replaced by O(eta), where eta=exp(-min(A0 Z,c5 Z^2/T)) and c5>0 is a sufficiently small constant depending on alpha, if

    T log(2T min(r,U)) <= c_alpha Z^2,     r <= exp(U^alpha).

The minimum reflects maximum singular weights rather than their sum. This regime includes the prior c Z^2/log Z prefix scale for small r, and allows substantially more prescribed pairs when T is smaller. The two regimes are separate sufficient hypotheses, not necessary bounds or claims of sharpness.

## 1. Rechecking the weighted prime supply

Use alpha0=(1+sqrt(5))/2, F=Q(sqrt(5)), and K_k=Q(zeta_(2k),alpha0^(1/k)) for odd k>=3. The earlier exact degree computation is sound: alpha0 is not a pth power in F for odd prime p (an alleged unit root u has norm -1 and integral trace u-1/u strictly between 0 and 1). The positive radical has degree p by taking the product of its conjugates if its degree were smaller; the product is real and the odd-order root of unity must be 1. The resulting real extension has nonreal conjugates, hence cannot be a subfield of the abelian cyclotomic compositum. This rules out pth powers in Q(zeta_(2k),sqrt(5)) and gives k phi(k)<=D_k=[K_k:Q]<=2k phi(k). The compositum of K_k,K_l is K_lcm(k,l) by Bezout on the radical exponents and the cyclotomic compositum. The cyclotomic and radical discriminant tower bounds give root discriminant <=10 k^2.

The earlier gcd sum can be rederived without any independence of k,l. In the bin I_R of the R odd indices strictly between 2R and 4R, sum 1/D_k >=1/(32R). With d=gcd(k,l), a'=k/d,b'=l/d, lcm=d a'b', one has

    1/D_lcm <= (d^2/(16 R^4)) (d/phi(d)) (a'/phi(a')) (b'/phi(b')).

Use sum_(j<=V) j/phi(j)=O(V), by expansion into squarefree divisors and the convergent product over 1+1/(p(p-1)). Sum a',b'<=4R/d, then d<=4R, obtaining sum 1/D_lcm=O(1/R).

The page image of Lagarias--Odlyzko, *Effective Versions of the Chebotarev Density Theorem*, page 5, equations (1.6)--(1.8), was checked in this run: https://aareyanmanzoor.github.io/assets/articles/lagarias-odlyzko.pdf#page=5 . For normal K_m, the Stark gap is at least a constant divided by max(log Delta_m, Delta_m^(1/D_m)); the ordinary error is O(x exp(-c sqrt(log x/D_m))) above the indicated degree/discriminant threshold. Thus for m<=16H^2, x>=exp(A(2H)^16), sufficiently large absolute A, the relative error in each identity-class count is <=1/10, since D_m=O(H^4), log Delta_m=O(H^4 log(2H)), root discriminant O(H^4). This verifies the dyadic subtraction, not just a cumulative lower bound.

Fix kappa=1/200, L=floor(kappa Z), H=2^L T. For each rational prime q assign the largest qualified odd k, J(q), among the bins I_(2^j T), 0<=j<=L, or zero. For a dyadic block (x,2x] with x>=exp(A(2H)^16), first and second moments using the compositum and gcd sum above show at least c x/(R log x) primes splitting in some field from I_R. Pointwise J(q)>=sum_j 2^j T 1_(q qualifies in bin j); summing the moment lower bounds gives weighted supply >=c (L+1)/log x on the block. Also 2T<J(q)<4H and P(q)|(q-1)/J(q), where P is the full Fibonacci-pair period. Hence at most T(q-1)/J(q) residues can occur among all prefix shifts, independently of subsequent restrictions. These estimates recheck the precise prior dependencies of the construction.

For Q>=exp(A(2H)^16) and B>Q, summing full dyadic blocks from Q to B gives weighted supply

    >= c2 (L+1)(log log B-log log Q-O(1)).

The absolute endpoint loss is harmless when the logarithmic span is sufficiently large. No assumption of splitting independence across bins is made.

## 2. A stronger period filter

Replace the earlier logarithmic period cutoff by P(q)>q^(1/3). In (x,2x], every excluded q divides F_s for s<=floor((2x)^(1/3)), because the period returns the initial pair (0,1). The logarithm of the product of those positive Fibonacci numbers is O(x^(2/3)); hence there are O(x^(2/3)/log x) excluded primes in the block. Their weighted loss is O(H x^(-1/3)/log x). Summing geometrically above Q gives O(H Q^(-1/3)/log Q)=o(1) in both parameter regimes below. In particular this strong period filter does not require an unproved generic order lower bound.

## 3. The maximum envelope and protected-mass estimate

Each h_i is unique in the entire prefix inventory (s>=2,1<=t<=T): for s_i>=4T+4 the two adjacent Fibonacci gaps exceed C_T<4^T. The h_i are distinct and <=2X^(1/4) for large X. Take Y=ceil(3 log X)+5, and indexed inventory I of s=2..Y, t=1..T with all protected pairs removed. For each z=F_s+C_t in I put

    w_i(z)=prod_(p>2 prime, p|h_i-z) (p-1)/(p-2),
    W(z)=max_i w_i(z).

No zero difference occurs, and log(2+|h_i-z|)=O(Y). Uniformly w_i(z)<=C log Y<=C' U: compare (p-1)/(p-2) to p/(p-1), whose ratio has convergent product, and split at p=Y. For p<=Y use Mertens, and for p>Y use the divisor-log budget O(Y) to bound the sum of reciprocals by O(1/log Y). This proof applies to differences between protected shifts as well.

In addition, the uniform row first moment inherited from generation 61 has sum_s w_i(F_s+C_t)=O(Y). One may rederive it by telescoping the product by its largest prime, bounding each term at q by C(log(2q))^D/q, and counting at most 4(Y/P(q)+1) occurrences of a specified Fibonacci residue (Cassini gives at most four states per period). Factors q>Y^2 have total reciprocal mass O(1/(Y log Y)); after truncation the 1/Y term is o(1). The remaining series sum (log(2q))^D/(q P(q)) converges by exactly the product-of-Fibonacci-numbers dyadic argument in section 2 for the small-period primes, and P(q)>q^(1/3) otherwise. All constants are uniform because log(2+|h_i-z|)=O(Y). Thus

    sum_I W(z)/Y <= C T min(r,U).

This is the key improvement: each individual singular weight is bounded by the same maximum, whereas summing all r weights incurs an unnecessary initial factor r for large families.

Before CRT selection fix the two shifted endpoints for each h_i. Page's theorem and the individual-modulus PNT with exceptional term (Drappeau--Fiorilli, DOI 10.1112/tlm3.12030, Theorem 1.2 and eq. (1.4), https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/tlm3.12030 ; HTML checked in this run) give at most one exceptional conductor per endpoint. Delete one odd factor of each existing conductor that divides twice the full retained odd-prime product; such a factor exists since the conductor is then squarefree and not 1 or 2. At most 2r primes are deleted, costing <=8rH/Q weighted supply. No exceptional zero is computed or assumed absent.

Start M=1,a=0. Process remaining q in increasing order and keep gcd(a-h_i,M)=1. Define

    A_M=(M/phi(M))/Y * sum_(z in I, gcd(a-z,M)=1) W(z).

Set eta=U^(-A0). While A_M>=eta, let mu be the normalized surviving weight distribution on residues mod q. The union of the r protected residues contains at most 4Tr(Y/P(q)+1) indexed shifts in the entire inventory. Hence, using W<=C U, M/phi(M)<=C log q and P(q)>q^(1/3), its normalized mass is at most

    C eta^(-1) U T r log q (q^(-1/3)+1/Y).

Whenever q>=Q, r<=Q^(1/12), log q<=b U, log Q>=U^gamma for some fixed gamma>0 and T=O(Z^2), this is o(1) uniformly: the first term is bounded by a power of U times Q^(-1/4), and the second by a power of U times (log X)^(b/12-1). In both regimes it is <=1/4 for large X. If A_M>=eta there is some survivor; the support bound from section 1 yields a nonprotected residue with mass at least 3J(q)/(4T(q-1)). Choose it for a modulo q, preserving all h_i, and update by CRT. Exactly

    A_(Mq)/A_M = q/(q-1) (1-mu(b_q))
               <= 1-J(q)/(4T(q-1))
               <= exp(-J(q)/(4Tq)),

using J(q)>2T. No random independence, no approximation to a weight, and no assumption of disjoint shift values is involved. Repeated shift values retain their indexed multiplicities. Sufficient weighted supply to force A_M<eta is 4T log(C T min(r,U)/eta)+O(T).

## 4. Parameter choices

For the first regime let B=exp(b U), Q=exp(b exp(-K T) U). Choose K a sufficiently large absolute constant depending on A0, then c small enough that Kc<=1/4. Uniformly for T<=cZ, log log Q=Z+log b-KT>= (3/4) Z+log b. Since log log(exp(A(2H)^16))=16 log(2H)+log A <=(16 kappa log 2+o(1))Z, the Chebotarev cutoff holds. The logarithmic span is exactly K T. The supply from section 1 is >= c3 kappa K Z T (enlarge K to absorb endpoint loss). Strong-period and conductor deletions cost o(1), because H=exp(O(Z)), r<=Q^(1/12) and log Q>=U^(2/3) eventually. The contraction needs O(T((A0+1)Z+log T+1))=O_A0(TZ) weighted supply, so the fixed large K suffices. This yields the first regime's claimed family size r<=Q^(1/12). In particular fixed T permits r up to a positive power of log X.

For the second regime choose beta=max(1/2,(1+alpha)/2)<1, Q=exp(U^beta), B=exp(bU). Here T=O(Z^2), so log log Q=beta Z exceeds the Chebotarev cutoff, and r<=exp(U^alpha)<=Q^(1/12) eventually. The span (1-beta)Z+log b gives supply >=c4(1-beta)Z^2, with losses o(1). The initial condition T log(2T min(r,U))<=c_alpha Z^2 alone does not absorb eta when T is much larger than Z. For this larger-prefix regime, therefore use the following adaptive tolerance: eta=exp(-min(A0 Z, c5 Z^2/T)), with small absolute c5 depending on beta and the supply constant. This tends to zero uniformly but is not necessarily U^(-A0) at the full Z^2/log Z prefix scale. The contraction needs at most 4T log(C T min(r,U))+4 min(A0 TZ,c5 Z^2)+O(T), within the supply on choosing c_alpha,c5 small. At the full prefix scale the actual error is O(eta), not O(U^(-A0)); the near-purity assertion in this regime is with this eta. When T<=c5 Z/A0 it is O(U^(-A0)) as in the first regime. The count lower bound with absolute c1 remains valid throughout. The protected-mass bound remains valid since eta>=U^(-A0).

In both cases log(2M)<=log 2+B log B <=(log X)^(2b) eventually, with 2b<=1/8 and 2b<=delta. No exceptional conductor divides 2M. This guarantees the required uniform prime-counting range and H'=X/(2M)+O(1)=X^(1-o(1)).

## 5. Near-purity and the full prefix-free proportion

For each i refine the common progression to n=h_i+1 mod 2, modulus M'=2M. By the conductor avoidance and the classical individual-modulus PNT with exceptional term, subtract the two endpoint formulas. The error O(X exp(-c sqrt(log X))) and prime powers are negligible compared with X/phi(M'), since log M'<=(log X)^(1/8). Every protected prime residual is ~X; its log differs from log X by O(1). Hence there are (1+O(1/log X)) X/(2 phi(M') log X) protected prime translates (the exponential error is smaller than this relative error uniformly).

The nonunit competing shifts yield a prime only when the residual equals a prime divisor of M'; at most TY omega(M') such exceptions, negligible. For each unit unprotected shift z, use the uniform two-linear-form upper sieve with leading bound C H'/(log H')^2 (M'/phi(M'))^2 w_i(z) and O((H')^(1/16)) error, as in generation 61. Its denominator bound follows by restricting squarefree divisors to primes <=D^(1/8) with D=floor(sqrt(H')), then Markov on log d under the Euler-product weights (expected log d<=2 log(D^(1/8))+O(1)); the denominator is >=c (log H')^2 (phi(M')/M')^2/w_i(z). This uses at most two occupied classes at primes not dividing M'; the small-prime-value exceptions are O((H')^(1/16)). It is an upper bound only, not a lower bound on prime pairs. Reference: Montgomery--Vaughan, *The large sieve*, Corollary 1, https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=2 (Corollary 1 and Theorem 2 page images checked in this run).

After parity refinement each individual normalized survivor weight is <=2A_M<2 eta, since w_i<=W. The sum of upper sieve main terms divided by the protected prime count is O(eta), and the sum of errors is o(U^(-A0)); all inventory and modulus sizes above justify this uniformly. The other protected pairs, omitted from I, each have w_i(h_j)<=C U and are distinct; their total pair-sieve main term relative to the protected count is O(r U log B/log X)=o(U^(-A0)), since r<=B^(1/12) and b<=1/16. Thus a fraction 1-O(eta) of every protected prime-translate set has no other prefix representation. This proves the quantitative uniqueness claim, with the adaptive eta specified for the second regime.

For the prefix-free statement fix either parity, regardless of the protected shifts. The unprotected unit shifts have prime counts bounded by the classical Brun--Titchmarsh inequality applied to each residual interval (length X/2+O(1) and modulus M'), at most C X/(phi(M') log X) each. The same bound holds even if the residual interval crosses zero, by restricting to positive residuals. Divide the union bound by the number of members of the progression, H'~X/(2M'). Since each W>=1, the number of surviving indexed shifts divided by Y is <=(phi(M)/M) A_M. The resulting relative fraction of targets with an unprotected witness is O(A_M Y/log X)=O(eta), plus the negligible nonunit exceptions. The protected shifts add at most O(r (M'/phi(M'))/log X)=o(U^(-A0)). Thus the relative fraction with any prefix witness is O(eta) in BOTH parity refinements, completing the deduction.

## 6. Finite exact regressions and scope

Run python3 envelope.py. It independently compares modular eigenvalue splitting tests and full pair periods (divisor-reduced fast doubling plus exact recurrence), checks the weighted bin bound, and verifies the maximum envelope using residue masks and exact fractions from integer differences. The finite weights use primes <=43 only, not the full analytic weights. In 126 scenarios with up to 32 protected pairs, every performed contraction is checked by exact integer/fraction inequalities and full gcd refiltering. The 71 steps that failed the finite protected-mass guard were skipped rather than asserting the analytic guard at finite scales. Mock conductors are not actual exceptional characters. Five larger genuine split primes deliberately exercise the strong period cutoff, with complete trial division and exact period checks; the ordinary small inventory had no such deletions. See envelope.log for exact counts and receipt hashes.

The novel part is the maximum envelope and strong-period filter together, yielding polynomial-logarithmic families for fixed T, a saturated family-size tradeoff, and near-purity of the prime-translate sets together with a prefix-free majority tending to one. The earlier g64 Fibonacci-gap estimates, aggregate contraction and parity/exceptional-conductor logic were rechecked by this fresh derivation; the numerical regression is not evidence for the analytic prime estimates. The complete root remains open. This does not prove that any prefix-free integer lacks a representation in later Catalan rows, and does not claim novelty outside the documented branch literature. External independent analytical review and formalization are still required.
