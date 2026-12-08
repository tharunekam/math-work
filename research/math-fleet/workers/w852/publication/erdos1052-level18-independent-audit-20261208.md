# Independent level-18 cofactor certificate audit and expanded square obstruction

Scope: independent arithmetic review for the existing E1052 level-18 owner; not a new claim, an official filing, or a Lean kernel verdict. Preserve the owner's staged reduction and H1 exactly.

Frozen shared branch: 324271f2de2e0a5bb739c6b0df3c51033d8f5aa1.
H1 blob: af6e424aa22e07e34be82b750695741143153b78 (56,316 Unicode characters).
Reduction blob: e9f63f3ee38ffb9441b7395ee34580c203fdd0f7.
Canonical snapshot: bb474e132eb36c876edd945c4ec0d57fb5942be9; parent blob 9fe347143a2c68bbd50233f7813a850b3d3ad1c0; new reduction absent. Child canonical read returned HTTP 429, not proof of absence.

## Exact independent replay

The arithmetic parser read the actual H1 source from the frozen branch, not a reconstructed list. It verified 66 Lucas primality certificates (300 modular exponentiation tests), all 52 ordinary prime vertices, all 23 finite exclusion branches, 41 seed congruences, 12 successor edges, five terminal-square witnesses, and 18 distinct-component meeting witnesses. All assertions passed.

The primality replay used binary modular exponentiation rather than the candidate's base-16 recursion. Each factor of p-1 was either an earlier certified prime or was independently trial-divided. The full factor product, fuel bound, Fermat equality and order tests were checked. Each exclusion row was parsed for its actual d, seed primes, routes and terminal repeated prime, and each route and congruence was checked.

This does not independently validate Lean elaboration, the imported lemmas' signatures or the stock checker. Keep the two successive filing order and do not file the H1 until its reduction is canonical.

## Expanded square obstruction

Under the parent's ordinary-prime assumptions, write m = 262144*d. If an ordinary prime q divides 53^m+1 and an ordinary prime r has r^2 | q+1, then v_53(n) cannot be congruent to m modulo 2m. Indeed ud_pow_add_one_dvd forces q | 2n, chain_step forces q+1 | 2n, and square_kill contradicts unique repeated odd prime 53. These are exactly the parent lemmas used by the current H1 square_path proof.

In particular this works for **any** odd prime square r^2 (r != 53), and any q with the modular seed, not just q = 2 modulo 53 and r = 3. For q = 524288*d+1 one can obtain the seed uniformly whenever q mod 53 is a quadratic nonresidue, by quadratic reciprocity and Euler's criterion. Alternatively the finite rows below directly verify the modular seed.

The following 19 additional prime cofactors d up to 10000 are not multiples of any of the 23 listed exclusions and do not satisfy the existing q%53=2 / 9|q+1 rule for their displayed q. They are additional exclusions supplied by the generalized square test (not a claim that no other known or pending argument excludes them).

| d | q | r |
|---:|---:|---:|
| 71 | 37224449 | 3 |
| 1217 | 638058497 | 7 |
| 1601 | 839385089 | 3 |
| 1709 | 896008193 | 3 |
| 2339 | 1226309633 | 3 |
| 2687 | 1408761857 | 7 |
| 3371 | 1767374849 | 5 |
| 3527 | 1849163777 | 3 |
| 4481 | 2349334529 | 3 |
| 4517 | 2368208897 | 3 |
| 5147 | 2698510337 | 3 |
| 5381 | 2821193729 | 3 |
| 5471 | 2868379649 | 3 |
| 5639 | 2956460033 | 11 |
| 6101 | 3198681089 | 3 |
| 7541 | 3953655809 | 3 |
| 7817 | 4098359297 | 11 |
| 8147 | 4271374337 | 17 |
| 9791 | 5133303809 | 3 |

The search checked 1210 eligible prime d and 89 prime seeds of the displayed shape. The following standalone Python replay regenerates the exact rows using integer trial division and modular exponentiation.

```python
from math import isqrt
def prime(n):
    return n >= 2 and (n == 2 or (n%2 and all(n%i for i in range(3,isqrt(n)+1,2))))
F = [9,19,37,73,107,109,113,197,281,467,827,853,1033,1129,1597,1613,1873,2141,2307,2571,3153,3651,3821]
rows = []
tested = seeds = 0
for d in range(3,10001,2):
    if not prime(d) or any(d%x==0 for x in F): continue
    tested += 1
    q = 524288*d+1
    if not prime(q): continue
    seeds += 1
    if pow(53,262144*d,q) != q-1: continue
    r = next((j for j in range(3,isqrt(q+1)+1,2)
              if j!=53 and (q+1)%(j*j)==0 and prime(j)),None)
    if r and not (q%53==2 and (q+1)%9==0):
        rows.append((d,q,r))
assert (tested,seeds,len(rows)) == (1210,89,19)
print(rows)
```

The complete registered E1052 root and residual bound remain open. The new rows are paper/arithmetic evidence only. They may be useful in the existing owner's residual analysis after the staged H1 is resolved. Do not change the registered statement or the in-flight proof in order to add them.
