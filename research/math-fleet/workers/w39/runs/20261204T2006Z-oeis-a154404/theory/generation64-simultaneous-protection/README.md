# A single common progression protects a growing family of prescribed shifts

W39 generation 64, exact registered indices s>=2,t>=1 and odd prime. This is a written analytical extension of generation 63 [8018ee623592ef9d0e2e542a78578a81a716e56f](https://github.com/tharunekam/math-work/commit/8018ee623592ef9d0e2e542a78578a81a716e56f), using the earlier uniform second-moment/upper-sieve estimates (generation 61, 4d57ef450ac90f1154b185a33119b0a139c971ec) and weighted dyadic splitting supply (generation 62, fef8aca00a0ab16f4b160afbc6fa0b9628482e15). Those analytic inputs and this extension are not independently reviewed or Lean checked. The full original positivity conjecture remains unresolved.

## Statement

Write Z=log log log X. There are absolute c,c1>0 such that, for every fixed delta>0, all sufficiently large X, integers T,r>=1 satisfying

    T log(2rT) <= c Z^2,       log(2r) <= c Z,

and any set of r distinct prescribed pairs (s_i,t_i) with s_i>=4T+4, 1<=t_i<=T, F_(s_i)<=X^(1/4), the following holds. There is ONE odd squarefree M and ONE residue a modulo M such that, for each i separately, at least

    c1 X/(phi(2M) log X) >= c1 X exp(-(log X)^delta)/log X

integers n in [X/2,X] congruent to a mod M and to F_(s_i)+C_(t_i)+1 mod 2 have exactly one indexed registered representation in the first T Catalan rows, using the prescribed pair (s_i,t_i). The sets of targets for different i are disjoint. The two target parities therefore share the odd modulus and residue; no assertion is made that the same n has several protected representations. There is no restriction on witnesses in rows t>T.

In particular, taking r=2T and choosing one protected shift for each Catalan row and each parity yields a common odd progression supporting every row as the unique prefix witness, simultaneously, at the previous c' Z^2/log Z prefix scale. Taking T of order Z with small absolute factor allows a family of exp(c' Z) prescribed pairs. This is a simultaneous-prescription result, not a larger asymptotic prefix scale when only one pair is protected.

## 1. Uniform weighted prime supply

Fix kappa=1/200, L=floor(kappa Z), H=2^L T. For all sufficiently large X, uniformly in the stated parameter range, set Q=exp(A(2H)^16) as in generation 62 and B=exp(exp(Z/4)). The assumption gives T=O(Z^2); consequently

    log log Q = log A + 16 log(2H) <= Z/8,
    log log B = Z/4.

Use the bins I_j of odd Kummer indices strictly between 2R_j and 4R_j, R_j=2^j T, 0<=j<=L. Assign each rational prime q its largest splitting index J(q) among all bins, or zero. The generation-62 moment calculation (exact compositum, degree bounds, gcd overlap sum and effective Chebotarev for m<=16H^2) gives on each full dyadic block (x,2x] above Q

    sum J(q)/q >= c2 (L+1)/log x.

This uses J(q)>=sum_j R_j 1_(q qualifies in bin j), with no independence between bins. Summing full blocks up to B gives >=c3 Z^2, since L+1 is proportional to Z and the log-log span is at least Z/8. Discard primes with full Fibonacci pair period P(q)<=(log q)^6. As before the loss is O(H(log Q)^11/Q)=o(1), by bounding the logarithm of the product of the relevant Fibonacci numbers on each dyadic block. Each retained q satisfies J(q)>2T, J(q)<4H, P(q)|(q-1)/J(q). Every subset of indexed shifts in the first T Catalan rows occupies at most T(q-1)/J(q) residue classes mod q.

## 2. Simultaneously avoid all exceptional conductors

Put h_i=F_(s_i)+C_(t_i). These h_i are unique indexed shifts in the entire first T rows: the adjacent Fibonacci gaps at s_i>=4T+4 exceed C_T<4^T, and the positive Catalans are strictly increasing. In particular the h_i are pairwise distinct. The growth restriction on T gives C_T<=X^(1/4) for large X, so h_i<=2X^(1/4).

Before choosing any CRT residue or subproduct, fix both endpoints x_i^+=floor(X)-h_i and x_i^-=ceil(X/2)-1-h_i for every i. The classical Page theorem gives at most one exceptional primitive character for each endpoint. For every existing exceptional conductor d which divides 2 times the full retained odd-prime product, delete one of its odd prime factors from that product. Such a factor exists: d is squarefree if it divides this product, and a nonprincipal primitive exceptional character has conductor neither 1 nor 2. No d then divides twice any subproduct of the remaining primes. There are at most 2r deletions, costing at most 8rH/Q=o(1) weighted supply. This remains true uniformly since r<=exp(cZ) and Q grows much faster. No actual exceptional character is computed or assumed absent. The relevant individual-modulus prime-counting formula is the classical exceptional-term formula in Drappeau--Fiorilli (2021), Theorem 1.2 and equation (1.4), DOI 10.1112/tlm3.12030, with their reference [11], Corollary 11.17, in the smaller range M'<=exp((log x)^(1/4)). The source's HTML was checked in this run. This is not an invocation of their first-moment theorem.

## 3. Aggregate normalized CRT contraction

Take Y=ceil(3 log X)+5. All possible prefix witnesses with n<=X occur at s<=Y. Let I contain the indexed pairs 2<=s<=Y,1<=t<=T except ALL the r protected pairs. For z=F_s+C_t from I define

    w_i(z)=prod_(p>2 prime, p|h_i-z) (p-1)/(p-2),
    w(z)=sum_i w_i(z).

No zero difference occurs. The generation-61 uniform second moment per row applies to every i: its proof uses only log(2+|h_i-z|)=O(Y), the four-state bound per Fibonacci period, and the convergent weighted prime-period series. Here h_i<=2X^(1/4) and every z<=exp(O(Y)), so the constants are uniform. In particular the sum of w over I divided by Y is O(rT).

Start with odd M=1 and a=0. For selected primes in increasing order define

    A_M = (M/phi(M))/Y * sum_(z in I, gcd(a-z,M)=1) w(z).

Keep gcd(a-h_i,M)=1 for every i. At a new prime q, while A_M>=eta for a fixed small positive absolute eta, let mu be the probability distribution on z mod q of the surviving aggregate weights. At any specified h_j mod q, Cauchy--Schwarz and the four-state bound give total unnormalized mass divided by Y <=C rT(P(q)^(-1/2)+Y^(-1/2)). Sum over at most r protected residues. As M/phi(M)<=C log q by Mertens (all selected primes are smaller than q), the normalized mass of their union is at most

    C r^2 T eta^(-1) ((log q)^(-2)+log q/sqrt(Y)).

Choose c small relative to kappa. The first term tends uniformly to zero: log q>=A(2H)^16, H>=2^L, r<=exp(cZ), T=O(Z^2), so r^2T/(log q)^2<=O(Z^2)exp((2c-32 kappa log 2)Z+O(1)). The second term tends uniformly to zero since log B=exp(Z/4), r^2<=exp(2cZ), Y is of order log X, and log log X=exp Z. Thus protected mass is <=1/4 for large X.

At most T(q-1)/J(q) residues carry any surviving weight. Outside the protected residues there is one residue b with mu(b)>=3J(q)/(4T(q-1)). Adjoin q and impose a'=b mod q and a'=a mod M. This keeps every protected shift coprime and gives exactly

    A_(Mq)/A_M = q/(q-1) * (1-mu(b))
                <= 1-J(q)/(4T(q-1))
                <= exp(-J(q)/(4Tq)),

since J(q)>2T. This step does not assume disjoint support or independent weights. Start with A_1<=C rT. The remaining weighted supply >=c3 Z^2 forces A_M<eta, because T log(2rT)<=cZ^2 with c sufficiently small (also absorb the fixed log(C/eta)). If there is no surviving weight, stop immediately. The final odd M and a are common to all pairs.

## 4. Protected prime counts and removal of competitors

For each i append the parity condition n congruent to h_i+1 mod 2. Write M'=2M and a_i for the combined residue mod M'. All protected shifts are coprime to the odd part; in particular gcd(a_i-h_i,M')=1. The individual normalized weight for unprotected competitors with gcd(a_i-z,M')=1 is at most 2 A_M<2eta, since the parity restriction only deletes survivors and M'/phi(M')=2M/phi(M).

The size bound is uniform:

    log M' <= log 2 + B log B = exp(o(log log X)).

Thus for every fixed delta>0, log M'<= (log X)^delta eventually; in particular M'<=exp((log X)^(1/5)). Both endpoints fixed above are comparable to X. Apply the classical individual-modulus PNT with exceptional term (section 2), whose exceptional conductor cannot divide M'. Subtract the endpoint counts, discard higher prime powers, and divide by log X to find >=c4 X/(phi(M') log X) protected odd prime translates, with an absolute c4. The exponential error is negligible because log M'=o(sqrt(log X)).

For each i, a nonunit competing shift produces a prime only if it equals a prime factor of M', accounting for at most TY omega(M') targets, negligible relative to the protected count. For each surviving unprotected shift apply the generation-61 uniform two-linear-form upper sieve with modulus M' and H'=X/(2M')+O(1). Its main term is at most C H'/(log H')^2 * (M'/phi(M'))^2 w_i(z), with O((H')^(1/16)) remainder. Summing and dividing by the protected count gives O(eta)+o(1), exactly as in generation 63, using Y=O(log X) and log H'~log X.

Other protected shifts h_j (j!=i) were omitted from the aggregate. If their prime translates are parity-incompatible or nonunit they are harmless or included in the finite prime-factor exception. Otherwise apply the same two-form upper bound to h_i,h_j. For nonzero |h_i-h_j|<=4X^(1/4), the standard Mertens product bound gives w_i(h_j)<=C log log X: split factors at log X and use sum of logarithms of the distinct prime divisors to control the tail. The ratio of these additional main terms to the protected count is at most

    C r (M'/phi(M')) log log X / log X
        <= C' r log B log log X / log X = o(1).

Their summed remainders are negligible as well. Choose eta sufficiently small, once, so that the union of all competitor events removes fewer than half the protected translates, uniformly over i. Each surviving n has exactly one indexed representation in the first T rows, at its prescribed pair. The target sets for different i cannot intersect because of uniqueness. Since phi(M')<=M'<=exp((log X)^delta), the stated lower bound follows.

## 5. Finite regression, audit and limits

Run python3 simultaneous.py. The program verifies the supplied thirteen rational primes by trial division, exact Fibonacci-pair periods by recurrence and an independent fast-doubling divisor test, then uses J=(q-1)/P(q) for the finite support check (this need not be the odd Kummer index from the analytic supply). In 192 exact scenarios, with family sizes up to 24, it verifies uniqueness of each protected pair, aggregated truncated singular weights in a common integer denominator, the support bound, the mass inequality, the exact normalized contraction by integer cross-multiplication, and independently re-filters every competitor by gcd at each step. It checks the common odd residue and parity refinement for every prescribed pair. Mock conductors are separately audited for every scenario; half the CRT scenarios use the full undeleted prime list to stress the contraction, and are not claimed to avoid those mock conductors. Eight scenarios/steps failing the finite protected-mass guard are skipped as required, rather than asserting the bound when it does not apply. Finite regressions verify only the arithmetic mechanism, not actual exceptional conductors, Chebotarev, prime distribution, or the analytic theorem. No independent analytical review or Lean verification is claimed.

The exact mathematical advance is simultaneous protection for a growing arbitrary family, with common odd modulus/residue and both parity refinements, not universal positivity or a full counterexample. The earlier full-target proof and counterexample search remain open.
