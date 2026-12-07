# Mixed ternary conductors for every prime q ≥ 13

Let T_p denote the Fibonacci pair period at an odd prime p and put d_p=T_p/gcd(T_p,6). For either input parity, fix arbitrary target residues independently at any finite set of prime characteristics satisfying d_p | 2·13^A·3^J. On the sixteen compatible phase pairs for the shift F_s+F_t², more than 0.74% of all positions avoid every target residue, for arbitrary nonnegative A and J. The exact lower bounds from this replay are 0.7431922439% for even inputs and 5.6482511003% for odd inputs. Together with EXTEND-17.md this gives the uniform 0.65% lower bound for every prime q ≥ 13. The statement concerns a finite modular covering obstruction. It supplies no asymptotic theorem on prime values of the surviving shifts.

## The primitive product after two removals

Write h=a q^m3^k, where a=1 or 2 and m≥1. The relevant pair period is 2h. Set n=h for a=1 and n=h/2 for a=2, so n is odd. Write U_r=L_r in the first case and U_r=F_r in the second. Each prime of exact pair period 2h divides U_n. In fact, let M be the Fibonacci matrix. For a=1, M^n is an involution of determinant −1, so its trace L_n vanishes modulo p. For a=2, M^(2n) is a nonidentity involution of determinant 1, hence equals −I in odd characteristic. If M^n were nonscalar, its minimal polynomial would be X²+1; this contradicts determinant −1. As M^n is scalar, its off-diagonal entry F_n vanishes.

For any proper odd divisor t of n, a prime factor of L_t has M^(2t)=I by trace zero and determinant −1. A prime factor of F_t has M^t scalar and M^(4t)=I by the same determinant. Thus every exact-period prime divides U_n and is absent from U_(n/q) and, when k>0, from U_(n/3).

If k>0, put g=n/(3q). The integer
```
B=U_n U_g / (U_(n/q) U_(n/3))
```
is a multiple of the product of all distinct exact-period primes. To see integrality, put φ=(1+√5)/2 and X=φ^(2g). The rational B is the product of the algebraic unit φ^(−g(3q+1−q−3)) and either Φ_(3q)(X) for Lucas numbers, or Φ_(3q)(−X)=Φ_(6q)(X) for Fibonacci numbers. Indeed the cyclotomic ratio for the former is (X^(3q)−1)(X−1)/((X^q−1)(X^3−1)), and odd q gives the plus-sign version upon changing X to −X. Consequently B is an algebraic integer in the rationals and is an integer. Since neither denominator contains an exact-period prime, the divisibility follows. For k=0 instead use B=U_n/U_(n/q). The same geometric-series calculation, now with (X^q±1)/(X±1), gives integrality and divisibility.

In both cases B < 2φ^e with e=n(1−1/q) for k=0 and e=(2/3)n(1−1/q) otherwise. For k>0 put u=φ^(−2g)<1/2. In the minus-sign case the denominator of the correction to φ^e is at least (1−u^3)(1−u^q)>1/2 and the numerator is ≤1. In the plus-sign case the numerator is at most (1+u)(1+u^(3q))<2 and the denominator is ≥1. The same bounds with the single divisor factor apply when k=0. Also φ^1000<L_1000<2^695, with the last integer inequality checked by doubling. Thus log₂ B < 1+695e/1000.

For a group with an enumerated candidate set through L, subtract certified lower bounds for the logs of the proved small prime factors, and divide by a lower bound for log₂(L+1). This bounds the remaining number of characteristics. Each recognized candidate receives its actual phase incidence upper bound, including any unproved candidates in the preliminary order enumeration as an overcount. Beyond the order-sieve table apply the same logarithmic prime quota and the pre-existing prime-progression reciprocal-sum estimate. The comparison at each group always takes the smaller of the valid old and new bounds. The infinite tails after k=64 and q^m≥2^42 are exactly those in the previous estimates.

## Finite verification

The unchanged regular core has period K=54 and ten finite-field columns. Branching on residues proves strict thresholds 32,139 and 34,019 among its 46,656 positions, one threshold for each parity. The complement of this core is charged exactly as in the previously verified regular certificate. For true period 2,106 the five prime factors are fully accounted for. At normalized d=351, the largest multiplicities for the five primes in the input order are (292,298), (16,16), and three copies of (12,12) over the sixteen phase grids. Each denominator is 16·351². The finite reconstruction checks thirteen additional Atkin–Morain chains, terminal Pocklington certificates, and the earlier twenty-five elliptic chains. It recomputes every selected primitive factor bound and exact histogram. Four higher ternary levels use the independently verified linear cutoff rows for q=13, k=12,13, for both period types. The candidate TSV is the one already replayed by independent Fibonacci-doubling and quadratic-ring C++ programs in EXTEND-29.md.

Run `node check-13.mjs` from this directory or supply its path directly. The final rational lower bounds are compared in exact integer arithmetic with the values in thirteen-results.json.
