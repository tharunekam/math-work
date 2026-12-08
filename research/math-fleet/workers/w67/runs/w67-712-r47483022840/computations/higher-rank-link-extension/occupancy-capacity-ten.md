# Capacity-ten cyclic occupancy certificates (ranks six through nine)

Independent W67 lower strand. Let q=10. For each rank r in {6,7,8,9}, omit an r-set exactly when its fibre multiplicity vector belongs to the distinct cyclic rotations of the literal seeds in occupancy-capacity-ten.js. Every labelled 11-occupancy dominates a missing rank-r vector: the executed verifier enumerates all C(20,9)=167960 occupancies and deletes 11-r units in nondecreasing fibre order, checking membership in the explicit rotation set. Thus no 11-set is a clique, for arbitrary fibre sizes. For equal fibres of size L, the missing count is sum over omitted vectors a of product_i binom(L,a_i). The limit is P/10^r with P=sum r!/product_i a_i!, independently evaluated using sequential binomial factors over all rank-r patterns. All integer arithmetic is exact in the safe JS range.

| rank | P | coefficient P/10 | lower bound d(11,r) |
|---:|---:|---:|---:|
| 6 | 22280 | 2228 | 24443/25000 |
| 7 | 300800 | 30080 | 3031/3125 |
| 8 | 4582940 | 458294 | 4770853/5000000 |
| 9 | 86701210 | 8670121 | 91329879/100000000 |

## Additive capacity consequences

Let q=k-1. At rank seven the capacity-ten coefficient 30080 improves capacity nine's 30150; at rank eight the coefficient 458294 improves capacity nine's 472281. The earlier join lemma with block masses proportional to capacities proves d(k,7)>=1-30150/q^6 for q>=72 (capacities 9,10), and d(k,7)>=1-33223/q^6 for q>=32 (capacities 8,9,10: the integers 32 through 39 are sums of four capacities from 8,9,10; add 8). The threshold 32 is the cofinite threshold for this semigroup (31 is not generated). Rank eight has coefficient <=472281 for q>=72 and <=458294 for multiples of ten. Rank nine has coefficient <=8670121 for multiples of ten versus classical 8^8=16777216. Rank six certificate is not claimed to improve the best cofinite coefficient. These statements follow by joining blocks and comparing the capacity-weighted average of coefficients. No exact root value, literature priority, global optimum or Lean verdict is claimed.
