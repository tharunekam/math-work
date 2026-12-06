# A rank-five curve with seven rational marks and no positively marked integral chart

Specialize the symmetric seven-mark construction at the three radii 7, 13, 17. Their squares are in arithmetic progression. On the split two-isogenous target Y²=Z(Z−4051690105)(Z−10468093945), the seven prescribed points are rational and the Mordell–Weil rank is exactly five. In the entire rational isogeny class there is **no** triple of positive integers a<b<c and positive integer x for which (1+ax)(1+bx)(1+cx) is square. This tests arbitrary changes of rational origin and all three positive coefficients. [Symmetric progression construction](../symmetric-sextics/SymmetricSeven.md)

| Section | Z | Y |
|---|---:|---:|
| +7 | 10883401 | -21444912552624 |
| −7 | 3536086225 | -112421410655400 |
| +13 | 11778109729 | 345275058690408 |
| −13 | 2741674321 | -166584788560344 |
| +17 | 10510555441 | -53689405387464 |
| −17 | 2148786025 | 184437248041200 |
| τ | 3208542736 | -140139494061084 |

The first, second, third, fourth and sixth points form a basis modulo torsion. For p=4051690105 and q=10468093945 the bad primes are 2, 3, 5, 7, 11, 17, 23, 37, 269, 733, 1237, 2309 and 3012409. Exact local images give full two-Selmer dimension seven. The chosen points and the two independent torsion classes generate 128 Kummer classes. Good-reduction orders give torsion order four. Nonsquare Frobenius discriminants exclude all eligible odd prime isogeny degrees. At the outer two-torsion roots, pq and q(q−p) are nonsquares, and the middle kernel has negative product of differences. Thus all three two-neighbors have a single rational two-isogeny back to the original. No other member can have the full rational two-torsion required by a triple. [Descent and isogeny criterion](../eleven-five-mark-classes/README.md)

For a nontorsion point P write Z(2P)=N/d² in lowest terms. Then N is square and N>qd². On this double and subsequent doubles the homogeneous duplication gcd divides K=2¹⁶3⁴5⁴. The prime 2 has one collision of depth seven, 3 has one of depth two, and the ordinary odd depth-one primes contribute nothing on a double. At 5 all three gaps have valuation one. If 5 divides N its valuation is even, so the duplication numerator (N²−pq d⁴)² has valuation four. Otherwise the numerator is a unit. Telescoping along the doubles gives 24ĥ(P)≥log(q(q−p)²/K)>65 log 2>45, proving full-lattice minimum height greater than 15/8. The subgroup Gram determinant is below 4248, with least eigenvalue greater than 1.1212. Its covolume divided by the volume of a ball of radius √(15/8)/2 bounds the index below 84. Good-reduction characters exclude every possible odd index prime through 83. Full two-descent excludes an even index. [Height and saturation method](../five-mark-ranks-four-five/README.md)

For every possible positive mark write Z=N/D in lowest terms. The common-origin inequalities give Z>2q and q(q−p)D²<pN. The coefficient and j-heights are below 250, the five doubled basis heights are below 27, and the period-area bound 3π√(q/(q−p)) is below 13. The same explicit David estimate with Aᵢ=5000 as in the t=9932 calculation gives an initial word bound 10³⁵⁰. Certified logarithm intervals and lattice comparisons reduce the word bound to 85, 12, 10 and finally 8. Among 762 exact signed words up to negation and their 3048 torsion-translated abscissas, only five rational abscissas pass the common-origin inequalities. The divisor solver tests 20916 divisors and obtains zero integral charts. An independent direct scan tests all 170 possible first factors k across these five abscissas; every one fails at least one required integral ratio. [Detailed logarithm bound](../sadowski-9932-all-charts/README.md) · [Chart criterion](../EffectiveAllRationalCharts.md)

Run `node verify.mjs` to reproduce the rational group and both exhaustive arithmetic checks. Other specializations of the seven-mark family require their own analysis.
