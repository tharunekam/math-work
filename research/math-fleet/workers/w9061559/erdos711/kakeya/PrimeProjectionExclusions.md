# Prime-projection exclusions for low-totient cyclic matching

2026-12-08. Elementary written proof and finite exact Python audit, not Lean or official stock acceptance. No historical novelty claim. This strengthens the near-saturation problem, not growing-length arithmetic Kakeya or the prize root.

Let K(M) be the least positive common length ensuring distinct representatives for every family of arbitrary-phase progressions with distinct nonzero directions in Z/MZ. Put u=phi(M), rho=u/M. Along ANY sequence of moduli with rho tending to zero,

    K(M) <= M - (1-o(1)) phi(M) log(M/phi(M)).                 (1)

More precisely, for any fixed 0<epsilon<1, for sufficiently small rho along such a sequence, the integer complement ell=floor((1-epsilon)u log(1/rho)) suffices. This improves CentralPairExclusions.md, whose sufficient complement is (1-o(1))u, by a diverging logarithmic factor.

## 1. Exact finite criterion

Let 1<=ell<=M/2 be integral and k=M-ell. Write P_all for the distinct primes dividing M. Define

    E(M,ell)=min_{t|M,t>1} [u - 2(u/phi(t)) N_t(floor((ell*t-1)/M))],

where N_t(a)=#{1<=j<=a:gcd(j,t)=1}. For every subset P of P_all put Q=P_all\P and

    U(P)=min(ell, sum_{S subset P, |S| even} ceil(ell/prod(S))
                  -sum_{S subset P, |S| odd} floor(ell/prod(S))),
    C(Q)=sum_{p in Q, p<M} phi(M/p).

The empty product is 1. The following is a sufficient condition for k-term matching:

    U(P) <= 1+E(M,ell)+C(Q) for every P subset P_all.          (2)

Proof: let A be the union of any chosen subfamily, B=G\A its holes, h=|B|. If no full-order direction is eligible, all eligible rows are saturated (all proper orders are <=M/2); the saturated-coset theorem of CyclicOrderCompression.md proves Hall. If h<=1 Hall is automatic. Otherwise an eligible full-order direction lets us translate and multiply by a unit so that B lies in [0,ell-1]. These transformations preserve projection surjectivity and the number of eligible directions, with multiplication relabeling directions.

For a nonzero difference delta between two holes, let t=M/gcd(delta,M). For a unit direction d, the signed least absolute distance of delta/d must be <=ell-1 if an ell-term complement contains the two holes. By the surjectivity and equal fibre sizes of U(M)->U(t), the number of units violating this necessary condition is exactly u-2(u/phi(t))N_t(floor((ell*t-1)/M)). The two end intervals used in the count are disjoint since ell<=M/2 (also for t=2). Thus at least E(M,ell) unit directions are excluded, as soon as h>=2.

Take P to consist precisely of primes modulo which B omits a class. For each p in P choose one omitted class. For S subset P their simultaneous classes form a single residue modulo prod(S) by CRT. Its count in [0,ell-1] lies between floor and ceil of ell/prod(S). Inclusion-exclusion with the upper estimate on even terms and lower on odd terms proves h<=U(P).

For every p in Q, B hits all p cosets of the subgroup of order M/p. Every direction with gcd(M,d)=p is saturated at length k, hence excluded. Such directions number phi(M/p) for p<M, and the groups for different primes are disjoint, including when p^2 divides M. They are also disjoint from the excluded units. Thus at least E+C(Q) nonzero directions are excluded. Condition (2) implies total eligible directions <=M-1-E-C(Q)<=M-h=|A|. This holds for every subfamily, so Hall proves (2).

For prime M the checker harmlessly includes phi(1) in C(Q) for the hypothetical Q containing M: that Q cannot occur because B fits in an interval of at most M/2 sites. The stated criterion excludes this zero direction.

## 2. Uniform unit exclusion for small complements

If ell/M tends to zero then E(M,ell)=(1-o(1))u, uniformly in all divisors t. Indeed by Mobius inversion N_t(a)<=a phi(t)/t+tau(t). For t larger than a fixed T, tau(t)/phi(t) is uniformly small by the elementary divisor and totient bounds. For 2<=t<=T, once ell/M<1/T, the argument of N_t is zero. First take T large, then ell/M small. This proves the uniform assertion without any assumption on the distribution of differences in B.

## 3. The logarithmic improvement

Fix epsilon>0, rho->0, and set ell=floor((1-epsilon)u log(1/rho)). Then ell/M->0. Let

    w=prod_{p in Q}(1-1/p), v=prod_{p in P}(1-1/p)=rho/w.

The preceding inclusion-exclusion proof also yields the simpler estimate

    h <= ell v + 2^omega(M).

Here every individual CRT intersection has error at most 1, and the number of terms is 2^|P|. The error is o(u), by 2^omega(M)=M^{o(1)} and phi(M)=M^{1-o(1)}. The excluded proper directions satisfy

    C(Q) >= u sum_{p in Q} 1/p
         >= u (log(1/w)-C0),

for an absolute C0, since phi(M/p)>=u/p and sum over primes of [-log(1-1/p)-1/p] converges. The case p=M cannot occur in Q when an eligible full row exists.

If w>=sqrt(rho), then h<=u sqrt(rho) log(1/rho)+o(u)=o(u), and the uniform pair exclusion bound alone implies Hall.

If rho<=w<sqrt(rho), then log(1/w) tends to infinity uniformly. The function x log(1/x) is increasing on (0,1/e], so rho log(1/rho)<=w log(1/w). Consequently

    h <= (1-epsilon)u log(1/w)+o(u)
      <= C(Q)

for all sufficiently small rho. In this case proper-order exclusions alone suffice. Combining the cases proves the claimed bound for every fixed epsilon, which is equivalent to (1). No assumption of independent or random starting phases was made.

## 4. Exact audit and scope

The checker uses integer inclusion-exclusion, a subset zeta transform, exact unit-fibre counts, and independently enumerated modular inverse masks and cyclic gaps. It exhausts normalized supports through M=22 and samples larger moduli through 120; it also checks exact certificate margins for nine primorials through 7,420,738,134,810 using factorizations supplied directly. The binary search is only a way to find a certified complement, not a claim that the inequality margins are globally monotone or the threshold sharp. Two local native Python executions produced identical receipts. These tests check finite consequences of the proof, not its limiting analytic assertion.

The result concerns large progression lengths comparable to the modulus, including even moduli and unboundedly many prime factors. It does not improve the unrestricted polynomial exponent, prove the open modular child at its integer-power budget, or justify any new upstream PR. The existing endpoint and stock-accepted parent/H1 statuses are unchanged.
