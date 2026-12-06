# What the finite certificate establishes for the registered reduction

Nicholas Wierenga's Erdős 1191(ii) reduction R1 defines H1 using two fixed integers d and K. For every horizon N it asks for a subset of [1,N] with two properties. Each cutoff k between K and N must satisfy

    k ≤ |S ∩ [1,k]|² (1 + floor(log₂ k))^d.

Every positive difference of two marks in one dyadic block must identify its ordered endpoints among all such pairs. The reduction already proves the required compactness and encoding implications.

The W876 certificate supplies these exact finite instances for d=2, K=2 and **every N ≤ 38,240,584,704**. For any such N take the 5,432-point witness intersected with [1,N]. All cutoff counts through N agree with the original witness. On 2 ≤ k < 2³³ the independent scan proves |S ∩ [1,k]|² floor(log₂ k)² ≥ 4k/3, implying the required integer inequality. For 2³³ ≤ k ≤ N the prefix count equals M=5,432. The following constant-count calculation extends the original scan.

| floor(log₂ k) | Last k in dyadic interval | M²(1 + floor(log₂ k))² |
| --- | ---: | ---: |
| 33 | 17,179,869,183 | 34,109,657,344 |
| 34 | 34,359,738,367 | 36,145,614,400 |
| 35 | 68,719,476,735 | 38,240,584,704 |

At k=38,240,584,705 this fixed set first misses the H1 counting inequality. Additional marks could extend the horizon.

For the stronger bound A(k)² floor(log₂ k)² ≥ 4k/3, the largest allowable k in a plateau with exponent j is floor(3M²j²/4). For j=33 it is 24,099,535,152, beyond the end of that interval. For j=34 it is 25,582,243,008, inside the interval. Thus A(k) log(k)/√k ≥ 2 log(2)/√3 at every integer 2 ≤ k ≤ **25,582,243,008**. The exact finite endpoint here concerns the floor-log estimate used to prove the natural-log bound.

 For N<2 the cutoff condition is empty. If a−b=u−v with a>b and u>v, then a+v=u+b. Global uniqueness of unordered sums gives a=u and b=v, because the other matching would require a=b. Hence the difference condition holds for all pairs in the restriction.

The remaining quantifier is every natural N with fixed d and K. For the weaker H1 condition one may change the witness completely at each horizon. A successful construction also need only separate within-block differences. These are two freedoms a search for a single nested, globally Sidon sequence gives up. The existing R1 compactness theorem handles compatibility once a uniform proof covers all horizons.

[Registered R1 and compactness proof](https://github.com/lefttosolve2/open-math-agents/blob/6844f13ce295ce0210b95de1690eb3bfbbe6f859/reductions/Erdos1191.erdos_1191.parts.ii.R1.lean)
