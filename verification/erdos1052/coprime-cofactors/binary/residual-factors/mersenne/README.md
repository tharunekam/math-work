# Ancestry of the forced Mersenne prime divisors

Suppose n is unitary perfect, 53 is its unique repeated odd prime, and 13, 127, 211 and 421 divide n. Write $v_2(n)=2m$ for m odd and assume $v_2(n)\ge64$ and $2^{18}\mid v_{53}(n)$. For **each** prime $r\in\{8191,524287\}$ dividing n, follow its unique suppliers upward until the first ordinary prime supplied by the 2-component or 53-component. **That ordinary prime exceeds one trillion.** The [profile certificate](../profile/README.md) forces at least one of these two Mersenne primes and derives the three compulsory primes 127, 211 and 421 under its stated abundance hypotheses.

The following are necessary bounds on the first ordinary supplier s of r and, if s attains its least possible value, on the next ordinary supplier. When p = 2657 or 3761 divides m, none of the possible ancestors at or below the trillion cutoff can lie in either prescribed residual wing, including the extra pair when 3 divides m.

| r | Least candidate s | Order of 2 modulo s | Lower bound for the next supplier if s is least | Same bound when 3 divides m |
|---:|---:|---:|---:|---:|
| 8191 | 16381 | 16380 | 3472771 | 3472771 |
| 524287 | 1048573 | 1048572 | 436206367 | 2147477503 |

Run `node verify.js` in this directory. The generator in [child-sieve](../child-sieve/README.md) provides the ordinary trees. All primality tests, orders, divisibilities, and abundance intervals are reproducible from the sources. The problem of excluding the residual primes remains open.

## Finite ancestry

In the unitary divisor-sum product, each ordinary prime has exactly one incoming supplier. If it occurs in the component s+1 of another ordinary prime s, then s ≥ 2r−1 > r. Thus the reverse chain through a finite support reaches either the binary component or the repeated-prime component.

Use the full anchored catalog through $B=10^{12}$, before imposing any assumption on whether 3 divides m. The [catalog proof](../locked-profile/README.md) generates a conservative superset of actual ordinary primes with all their forced ordinary descendants. It contains 987 roots. Select each root whose transitive ordinary descendants, including itself, contain r. For 8191 there are 276 possibilities, including 49 direct suppliers. For 524287 there are 57, including 24 direct suppliers.

The order of 53 modulo any odd prime of $53^e+1$ has 2-adic valuation $v_2(e)+1$. In particular such a prime is 1 modulo $2^{19}$. None of the selected catalog vertices satisfies this congruence. None is 1 modulo 2657 or 3761 either, excluding the factors of exact order 4p or 12p specified in the residual binary construction.

To exclude even a root from the entire binary component, compute the order of 2 modulo each selected vertex q. A divisor of $4^m+1$ must have order 4d with d dividing m. Trial division factors q−1 and modular exponentiation certifies the order. The program records the following reasons in the order in which it applies them.

| Reason eliminating a binary origin | Ancestors of 8191 | Ancestors of 524287 |
|---|---:|---:|
| Wrong power of 2 in the order | 217 | 47 |
| d requires a forbidden divisor of m | 51 | 10 |
| A second supplier of 13 | 5 | 0 |
| Simultaneous occurrence of 3391, 6781 and 8191 exceeds abundance 2 | 1 | 0 |
| d requires 12661582013 as a divisor | 1 | 0 |
| Insufficient abundance after locking a forced subtree | 1 | 0 |

For the forbidden-divisor test, 5 cannot divide m since 25 divides $4^5+1$. For each other excluded divisor v, the following pairs give an explicit prime h dividing $4^v+1$. Each h is either a forbidden ordinary prime 2 modulo 3, or lies below the catalog cutoff and is absent from the complete catalog and the fixed primes.

| v | h | v | h |
|---:|---:|---:|---:|
| 7 | 29 | 9 | 37 |
| 13 | 1613 | 31 | 8681 |
| 11 | 397 | 37 | 149 |
| 61 | 733 | 17 | 137 |
| 19 | 229 | 383 | 4597 |
| 109 | 5669 | 13693 | 54773 |
| 41 | 10169 | 67 | 269 |

If 3 divides d, then 3 divides m and $4^3+1=65$ puts 13 in the binary component. A forced ordinary subtree that already supplies 13 is then impossible. In the abundance-collision case the exact product of the known core and the three listed ordinary abundancy factors exceeds 2.

The remaining large divisor $u=12661582013$ is 5 modulo 8 and is coprime to 13. The positive odd factor $H=2^u+2^{(u+1)/2}+1$ of $4^u+1$ is 2 modulo 3 and 1 modulo 5. The order of 2 modulo 53 is 52, so 53 cannot divide $4^u+1$. Consequently H has a prime divisor 2 modulo 3 different from 5 and 53. This prime would duplicate the supply of 3 from 5. Thus u cannot divide m.

## The last possible binary origin

The last vertex is 733722389293. It supplies 366861194647, whose ordinary children are 13, 127, 3391 and 8191. Fix the ordinary donor edges of this subtree and retain all catalog candidates compatible with them. Only 88 optional primes beyond the core remain. Sum the upper bound on every one of their logarithmic abundancy contributions, even if they cannot all occur together. In units of $10^{-18}$ this sum is at most 532118414665987. The lower bound on the log still required beyond the compulsory core is 560387466678076. The gap is 28269052012089 units. The [per-solution tail proof](../locked-profile/README.md) bounds the contribution of ordinary primes above the cutoff by 2100000000 units even before locking 13. The two exceptional powers add less than one unit. This closes the last origin.

Finally, the least suppliers in the first table are prime, and both base-2 orders are divisible by 9. They cannot be binary roots, since 9 divides m only if the forbidden prime 37 divides n. Both are 5 modulo 8, which also precludes a root of the 53-component here. Reading the possible direct suppliers of these two vertices from the full catalog gives the next-supplier bounds. For 1048573, the smallest candidate 436206367 also supplies 13, so it is unavailable when 3 divides m. The next candidate is 2147477503.
