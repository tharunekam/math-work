# Four high-cluster width bounds through exceptional exponent one million

Let e₁=R<e₂=K<…<e_t be exceptional weight exponents, all at most one million, and let D=Σ_{i≥2}(e_i−K). The two first moments cannot agree for odd ordinary supports of any size or index when t and D satisfy the limits below. The higher marks have arbitrary positions subject only to this sum. The exclusion even holds when there is no adjacent pair.

| Exceptional size t | D at most | Sufficient span e_t−K for arbitrary inner positions | Forced inverse prefix steps checked |
|---:|---:|---:|---:|
| 5 | 123898 | 41300 | 2437929 |
| 7 | 122470 | 24496 | 3415303 |
| 9 | 121041 | 17294 | 4391378 |
| 11 | 119612 | 13294 | 5367063 |

The span column uses the maximum possible sum of d−1 distinct offsets from 1 through the given span, where d=t−1. Smaller support sizes through 501 were independently checked at unbounded heights in the leading-term packet, exact replay 7aa388f956d00691307184e92d56c2fed035b217. Thus a counterexample here would have at least 503 distinct ordinary marks. Its sum of exponents is at least 503R+126253.

An ordinary realization shares its least exponent R with the exceptional support. Below the second exceptional exponent K it must follow the unique binary inverse of A=1+3·2^R because all exceptional higher terms are divisible by 2^K. In each inverse gap, the prefix P is fixed. The sum of ordinary exponents is also at least E=Σ_{i∈P}i. Put F=max(E,503R+126253) and c=bitlength((t+2)!). Normalized leading factorial moment comparison gives W₃(T)<2^(R+dK+D+c), while W₁(S)≥2^F. The whole interval is excluded when D≤F−R−dK−c. Its weakest bound is at its largest K. At E≥tH+c no later gap can matter, since every exceptional exponent is at most H. At K=R+1 the first ordinary mark is forced and the same cardinality lower bound suffices.

A second exact reduction handles large R at a single step. For K≤3R+3 use 503R+126253 directly. For K≥3R+3 the forced block from AdjacentTriples.md contains R+1 consecutive ordinary exponents starting at 2R+2, in addition to R,R+1. Its exponent sum is (5R²+13R+6)/2, which by itself rules out every arrangement once it reaches tH+c. At R=2097 this condition holds for all four stated cardinalities. The close-gap bound increases with R in every row, since 502−3d>0. Thus no result beyond the last explicit row relies on extrapolating a finite scan. The receipt caps individual lower bounds at 250000 and stores [certified D, minimizing K, visited inverse prefixes, large-R flag] for every R and t. The four global minima occur at R=1, K=711.

The cardinality restriction concerns only the odd ordinary supports occurring in the official problem. The triple result in TenMillion.md separately handles every ordinary support of either parity.
