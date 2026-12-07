# Unbounded ternary exponents with four factors of seven

Apply the normalized-period conventions of `SEVEN-PRODUCT-BOUNDS.md`. Every odd prime of normalized period dividing some $2\cdot7^4 3^j$ may have an arbitrary excluded residue. For any finite collection of these primes, more than 0.216058% of the admissible even-input pairs and 3.204588% of the odd-input pairs survive. The exponent $j$ has no upper bound.

| Maximum seven exponent | Maximum three exponent | Even input | Odd input |
|---:|---:|---:|---:|
| ∞ | 5 | 2.036943% | 5.025473% |
| 4 | ∞ | 0.216058% | 3.204588% |
| 5 | 7 | 1.096044% | 4.084574% |
| 6 | 6 | 1.021022% | 4.009552% |
| ∞ | 6 | — | 1.837163% |
| 5 | 11 | — | 0.222682% |
| 6 | 8 | — | 0.313549% |
| 9 | 7 | — | 0.019599% |

All bounds include the regular normalized periods dividing $2\cdot3^j$ with arbitrary $j$. Positive percentages are rounded down. Each row concerns the fraction of admissible index pairs after one choice of residue is made for each participating prime.

Fifteen primitive cofactors have stronger certified trial bounds. For $h=T/2$ we computed both full progression products through $2^{26}h$. Every resulting gcd is one. The replay checks all 1,509,949,425 terms against their original cofactors and repeats the earlier 29 lower-cutoff checks. The new quotas, both full modular residues, and the integer lower bounds are in `seven-products-26.json` and `seven-unbounded-four.json`. The checks for the nonnegative contributions and every unbounded tail use the earlier denominators and rounding rules.

```sh
node --max-old-space-size=512 check-seven-products-26.mjs
```
