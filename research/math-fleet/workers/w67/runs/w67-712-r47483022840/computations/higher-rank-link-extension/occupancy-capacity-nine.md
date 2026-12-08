# Capacity-nine cyclic occupancy certificates (ranks five through eight)

W67 independent lower strand. Let q=9. For each rank r in {5,6,7,8}, let M_r be the set of distinct cyclic rotations of the literal seeds in occupancy-capacity-nine.js. An r-set is omitted exactly when its nine fibre multiplicities are in M_r. Every labelled 10-occupancy b dominates a pattern a in M_r: the executable replay exhausts all C(18,8)=43758 b for each rank, independently of the heuristic discovery procedure, by recursively enumerating bounded rank-r suboccupancies. Consequently every 10-set contains a missing r-set, for arbitrary fibre sizes. On nine equal fibres of size L the omitted count is sum_{a in M_r} product_i binom(L,a_i). Its limiting density is P/9^r where P=sum_{a in M_r} r!/product_i a_i!. The replay independently calculates this weight by sequential binomial choices over every labelled rank-r occupancy (whose total word mass is 9^r).

| r | P | coefficient P/9 | d(10,r) lower bound |
|---|---:|---:|---:|
| 5 | 1719 | 191 | 6370/6561 |
| 6 | 20691 | 2299 | 56750/59049 |
| 7 | 271350 | 30150 | 55699/59049 |
| 8 | 4250529 | 472281 | 1436896/1594323 |

The candidates were discovered by randomized weighted greedy set cover and deletion, 100 trials per rank with NumPy seed 71267. No optimization verdict, literature priority, or Lean verification is claimed. The accepted literal certificates are independent of solver quality.

## Joining consequences

Use the earlier additive-capacity lemma (cyclic-occupancy-join.md). For q=k-1=sum_i c_i and block masses c_i/q, if each block has missing density <= A_i/c_i^(r-1), the joined graph has missing density <= sum_i c_i A_i/q^r, because only internal edges can be missing. Its clique capacity is at most sum_i c_i. This yields the following explicit consequences.

* Rank five: capacities 6,7,8,9 have A<=191. The integers 12,13,14,15,16,17 are respectively 6+6,6+7,6+8,6+9,7+9,8+9; induction by adding 6 covers every q>=12. Thus d(k,5)>=1-191/(k-1)^4 for every k>=13, also for k=7,8,9,10. This reduces the previous cofinite threshold k>=19.
* Rank six: capacity nine has A=2299; this supplies a separate certificate for k=10 and all q divisible by nine. It is not an improvement to the previous cofinite coefficient 2204 or 2108.
* Rank seven: capacity nine has A=30150, strictly below capacity eight's 33223. Thus d(k,7)>=1-30150/q^6 when 9 divides q. Using both capacities eight and nine gives A<=33223 for every q>=56 (56+t=8*(7-t)+9*t for 0<=t<=7, then induction adding 8). This extends the earlier multiple-of-eight family to a cofinite one.
* Rank eight: capacity nine gives d(k,8)>=1-472281/q^7 whenever 9 divides q, compared with the classical cyclic coefficient 7^7=823543. These are lower constructions only, not exact limiting densities.
