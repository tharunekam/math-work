# Limits of the finite Type I bank

The registered proof uses 859 triples `(a,d,f)` for the masked progression through `10^17`. A triple fits an input `p` if `f | 5a²d+1` and `5ad | p+f`. This directory gives the first failure of the original finite bank, the exact number of new triples needed in the next interval, and an explicit large prime and its ordered Egyptian solution.

## First stock gap

Between `100000000000000000 < p ≤ 101000000000000000` there are 1,405 masked integers. The original 859 triples miss four. The first is the prime `100058457671172001`, after exactly 88 passing integers. The explicit Lucas witness 58 has full order modulo this prime. Its minimum parameter width is `5ad=10005` and the corresponding new parameters are `(3,667,224)`. The receipt includes its three ordered denominators.

Exactly two new arbitrary valid triples are needed when the original 859 are kept. The triples `(426,5,149)` and `(50,5719,51099)` cover the four gaps. Their four arguments have common difference gcd 2,784,600 and are all 1 modulo that gcd. A triple hitting all four would therefore hit the unit, which the argument below excludes.

For both of the previously optimal fixed 649- and 653-triple banks, exactly four additions are needed. They miss the same seven integers in the new interval. Four of those seven have pairwise disjoint sets of all feasible triples. Enumerating the 21 pairs exhausts 12,023,397 divisor parameter pairs. These extension counts keep the indicated prior bank fixed.

## Exhaustive two-remainder test

Write `w=ad`, `m=5w`, `N=5aw+1`. If `fg=N` and `p+f=0 (mod m)`, then `p` is a unit modulo `m`, `f` has least residue `r=-p (mod m)` and `g` has least residue `s=r⁻¹ (mod m)`. Since `N<m²`, either `f=r` or `g=s`. Conversely, if `r | N` or `s | N`, one obtains a fitting triple by choosing `f=r` or `f=N/s`. For two distinct inputs the common `w` also divides their difference divided by five. These two observations make every pair classification in the receipt exhaustive.

## Arbitrarily large primes

For any width bound B and argument threshold T there is a prime p>T in the registered progression and all 25 masks for which every fitting triple has 5ad>B. Take a prime congruent to one modulo a common multiple of the base, the mask primes and every width up to B. The existence of arbitrarily large such primes is the elementary primes-congruent-to-one theorem. A fitting family at residue one would force both complementary factors of 5a²d+1 to be at least 5ad−1, which violates their product identity.

For the concrete stock bank let M be the least common multiple of its widths, the mask primes and 278,460. The first prime of the form kM+1, with k>0, is given by k=150. M has 417 digits and the prime has 419. Base 2 certifies that every preceding integer on the progression is composite. The full factorization of p−1 and the primitive root 521 certify primality by Lucas's criterion. Every stock triple misses. The least fitting width is 16,855, attained by `(3371,1,103494)`. The full ordered Egyptian solution is in the receipt. Four separate factor and nested-divisor hypotheses exclude this prime from the unbounded registered subproblem.

## Replay

Use the exact upstream proof blob `4ad8376080b3ef3fe8676209c38dd35a551238f7` and the two certificates in the neighboring `minimum-stock-bank` directory.

```sh
node verify-explicit-prime.mjs "$PROOF" > explicit-prime.replay.json
node verify-first-stock-gaps.mjs "$PROOF" ../minimum-stock-bank/certificate.json ../minimum-stock-bank/complete-nonunit-certificate.json > first-stock-gaps.replay.json
cmp explicit-prime.replay.json explicit-prime.json
cmp first-stock-gaps.replay.json first-stock-gaps.json
```

The original registered proof was individually accepted by `tools/check.sh`. Independent native Lean checks of the additional theorems are available on the worker branch at `3a97b2e5d7bf7c97174c433f79d9f86f8d2e830c` through [run 48220732174](https://github.com/tharunekam/math-work/actions/runs/48220732174).
