# Complete rational isogeny classes of two published five-input examples

For positive integers a<b<c, call x a mark if x>0 is integral and (ax+1)(bx+1)(cx+1) is a square. The table gives **every primitive triple with a mark** in the two rational isogeny classes of (1,24,97) and (1,55,276), together with every positive mark. A nonprimitive solution is obtained by scaling the triple by any divisor of its particular mark and dividing that mark by the divisor. The two five-mark examples are due to earlier work. [Dujella’s question and Petričević’s examples](https://mathoverflow.net/questions/511399/how-often-can-an1bn1cn1-be-a-square)

| Source class | Primitive coefficients | Complete list of marks |
|---|---|---|
| (1,24,97) | (1,24,97) | 1, 3, 5, 26, 3480 |
| (1,55,276) | (1,55,276) | 4, 8, 17, 89, 4870844 |
| (1,55,276) | (13,220,288) | 56 |
| (1,55,276) | (68,275,288) | 1 |
| (1,55,276) | (221,275,276) | 4408 |
| (1,55,276) | (221,13475,121716) | 22080 |

Both class maxima are five. All square roots and divisor tests are in classifications.json.

## Full groups

The positive monic coordinate Z=abc x+bc, with Y=abc y, gives Y²=Z(Z−p)(Z−q), where p=c(b−a), q=b(c−a). The following groups have torsion (ℤ/2)² and rank three. Each column lists a saturated integral Mordell–Weil basis. The heights use ĥ(P)=lim h(Z(2ⁿP))/(2·4ⁿ).

| | (p,q)=(2231,2304) | (p,q)=(14904,15125) |
|---|---|---|
| First point | (368,36432) | (15180,15180) |
| Second point | (552,40296) | (14520,58080) |
| Third point | (1104,38640) | (15840,102960) |
| Gram least eigenvalue greater than | 0.2260195 | 0.293697 |
| Gram determinant less than | 0.626 | 0.206 |
| Possible index strictly less than | 13 | 7 |

For each curve the full two-descent records the classes of Z and Z−p. Outside the bad primes all valuations are even by the distinctness of the roots modulo a good odd prime and the square-product equation. Local Kummer witnesses generate images of orders four at odd primes and eight at 2. The script pulls each annihilating binary character back to the two global signed squareclasses, adds the positive-real-abscissa condition and eliminates the resulting binary system. The resulting dimension is five, attained by the two-torsion and three listed points. Good reduction orders 8,12,16 at primes 5,7,11 for the first curve and 12,28,36,40 at 7,19,29,31 for the second bound torsion by four in each case. This independently recovers the ranks in the earlier marked-curve work. [Earlier rank and finite-index results](../../marked-curve-ranks/MarkedCurveRanks.md)

Write F=(N²−pq D²)² and G=4ND(N−pD)(N−qD) for the duplication map on the reduced abscissa N/D. Its homogeneous resultant is 256(pq(q−p))⁴. On both real components F≥max(|N|,D)⁴(1−p/q)². Coefficient norms give the upper bound on height change. The resulting interval for h(Z(2P))−4h(Z(P)) lies inside (−146,49) for the first curve and (−179,60) for the second. Six exact doublings per generator and generator sum give height intervals by telescoping. Polarization, an error-radius bound on the matrix norm and exact leading minors certify the displayed Gram bounds. [Duplication and Gram construction](../sadowski-rank-five/README.md)

## Excluding arbitrarily small heights by a finite search

Here gcd(p,q)=1. At any odd prime dividing a unique gap to order one, translate the colliding roots to 0,u with vℓ(u)=1, leaving the third root v a unit. If the input numerator is a unit the translated F is a unit. In the other case, vℓ(F)=2 and vℓ(G)≥2. The doubled coordinate has unit reduced numerator in these coordinates. Consequently at every nontorsion double the next duplication gcd has no factor at this prime.

More generally let e be the valuation of the unique even or odd gap at a bad prime ℓ. After the same translation, a numerator divisible by ℓ has denominator a unit. If twice its valuation differs from e, then vℓ(F)≤2e. If they agree, its valuation is e/2<e and vℓ(G)=e+vℓ(4). A unit numerator or a denominator divisible by ℓ gives a unit F. This bounds the duplication gcd on every double by K, where higher-depth odd primes contribute ℓ^(2e), odd depth-one primes contribute one, and two contributes at most 2^(2e+2). Integer translation of abscissas preserves this gcd.

Suppose ĥ(P)≤1/4 for a nontorsion rational P. Write Z(2P)=N/d² in lowest terms. It lies on the unbounded real component. Applying the archimedean lower bound and the local gcd bound along 2P,4P,… gives

    ĥ(2P) ≥ (log N)/2 + (2log(1−p/q)−log K)/6.

Thus N³ < 512 K q²/(q−p)², using exp(2)<8. Moreover N, N−p d² and N−q d² are positive integer squares because 2P lies in the kernel of the full two-descent. Enumerate N=A² up to that bound and d≤√(N/q). Test the other two squares and gcd(A,d)=1. Every resulting candidate R has ĥ(R)>1 by a rigorous six-doubling lower bound. The following exact counts and the individual height intervals are reproducible. Hence ĥ(P)>1/4 for every nontorsion rational P on both curves.

| (p,q) | K | Largest numerator tested | Candidate (A,d) pairs | Surviving doubled abscissas |
|---|---:|---:|---:|---:|
| 2231,2304 | 21233664 | 22124 | 156 | 1 |
| 14904,15125 | 384238404000000 | 9731033 | 38025 | 7 |

The lower height bound gives disjoint balls of radius 1/4 in the full rank-three lattice. Comparison of their volume with the certified upper subgroup covolume proves the stated index bounds. The local classes already give 2-saturation. At each remaining odd prime below the applicable index bound, the verifier uses three good reduction characters of full rank. This proves full saturation. On the curve (14904,15125), choosing a different set of independent points matters: the preliminary points (165,190740),(828,408204),(1080,457920) miss a point divisible into their subgroup by 5. For example, five times (15180,15180) equals −3,−1,−2 times those respective points, summed. The basis above clears this index.

## Exhaustion of all curves, origins and marks

For each odd prime degree in Mazur’s list the isogeny certificate gives a good Frobenius characteristic discriminant which is a nonsquare. None of pq, p(p−q), q(q−p) is a rational square. These are the three classes deciding full two-torsion on a 2-isogenous quotient. Thus those quotients have only their dual 2-isogeny back and their odd representations are unchanged. Only the stated split curve can realize an integral three-factor chart anywhere in each rational isogeny class. [Isogeny test](../sadowski-rank-five/README.md)

A positively marked abscissa Z=N/D satisfies Z>2q and q(q−p)D²<pN, so h(Z)<2log Z. Hence ĥ<log Z+9 for (2231,2304) and ĥ<log Z+10 for (14904,15125). The elementary specialization of David’s explicit bound uses r=3, Aᵢ=1000 and ℰ=e exactly as in the two preceding classifications. The height of the short model and of j are below 200 by the formulas in the rank-five proof, each doubled generator has height below 8, and the real-to-imaginary period ratio is at most √(q/(q−p))<9 in both cases. At M≥10³⁵⁰ the resulting inequality M²<10³⁵³(log M)⁸ is impossible. [Initial bound, proof and parameters](../sadowski-rank-five/README.md)

Directed Carlson intervals at precision 1520 and two unimodular four-dimensional lattice reductions give successively M≤148 and M≤19 for (2231,2304), and M≤130 and M≤17 for (14904,15125). Exhaustive signed-word period distances reduce the final caps to 12 and 10. Each integer change of basis has determinant ±1 and every squared Gram–Schmidt length exceeds 19H² at the relevant scale. For (14904,15125) the period exceeds 1/80, and the finite reduction uses the conservative inequality Z≤15125+(160/δ)² when the doubled logarithm has distance at least δ from an integral period. Negative ordinates and torsion translates are included by the signed doubled logarithms. [First logarithm certificate](../five-mark-1-24-97/RealLogarithms.md)

The arithmetic verifier enumerates every nonzero signed word up to common negation in these cubes, translates by all four torsion points and applies the two rational eligibility inequalities. For an eligible Z=N/D, the divisor N−pDk must divide N(N−pD), where k≥2 is the integer ratio of the marked abscissa to the origin. The other ratios are k(N−pD)/(N−pDk) and k(N−qD)/(N−qDk). Each quotient must be positive and integral, and the three-factor product must be a square. This criterion recovers each marked chart with its primitive coefficient gcd removed. [Complete reconstruction argument](../EffectiveAllRationalCharts.md)

| (p,q) | Nonzero words up to sign | Translates | Eligible abscissas | Divisors | Integral first ratios | All ratios integral | Squares |
|---|---:|---:|---:|---:|---:|---:|---:|
| 2231,2304 | 7812 | 31248 | 22 | 7089 | 9 | 5 | 5 |
| 14904,15125 | 4630 | 18520 | 37 | 137853 | 172 | 10 | 9 |

Run all three exact replay scripts from this directory.

```sh
node ../five-mark-1-24-97/verify-logarithms-2231-2304.mjs
node verify-logarithms-14904-15125.mjs
node verify-classes.mjs
```
