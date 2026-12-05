# Neither sign of an H2 upper period fits any cyclic subgroup coset of size at most 36

For every hypothetical upper period in the registered A087597 H2 construction, and for each sign of digit change, the smallest cyclic subgroup coset containing its positions has size at least **37**. Equivalently, for no factorization `w=mn` with `1≤m≤36` can all the rises, or all the falls, lie at positions congruent modulo `n`. This applies at every primitive width. It does not require a minimum number of jumps, since even two positions may generate a large subgroup.

Four further primitive widths are completely excluded regardless of the digit pattern. The endpoint data and complete prime certificates are in this directory.

| Primitive width | Largest v with v² dividing 10ʷ−1 | Square-class candidates checked | Nonconstant survivors |
| ---: | ---: | ---: | ---: |
| 102 | 3 | 10 | 0 |
| 105 | 3 | 10 | 0 |
| 108 | 9 | 64 | 0 |
| 132 | 33 | 450 | 0 |

## Reducing all spacings to 96 possibilities

Set `s=sf(10ⁿ−1)`, the squarefree part after removal of squares, and let `T` be the total size of the indicated sign's jumps. By the transfer argument in [GRID.md](GRID.md), `s|rad(mT)` and `1≤T≤9m`. For `n≥3` the sharp bound gives `s≥111`. Also `s≡7 (mod 8)`, and `s≡1` or `4 (mod 5)`, by reducing `10ⁿ−1=s z²` modulo eight and five. Enumerating the distinct divisors of the radicals for `1≤m≤36` and `1≤T≤9m` leaves exactly 96 candidate squarefree integers.

We first explain the rules for `n≥15`. Let `f` be the multiplicative order of ten modulo `s`. Since `s|10ⁿ−1`, necessarily `f|n`.

**Even order.** When `f` is even, write `N=10^(n/2)`. The two factors `N−1,N+1` are coprime and neither is square, by reducing them modulo four and three respectively. Write `d=sf(N+1)`; then `1<d<s`. As `N+1` is one modulo eight, two modulo three, and one modulo five, necessarily `d≡17 (mod 24)` and `d≡1,4 (mod 5)`.

The contributing primes of `d` can be assigned exactly. Write `2ᴸ` for the largest power of two dividing `f`. If the power of two dividing `n` were larger, every prime divisor of `s` would have its order dividing `n/2`. All would divide `N−1`, forcing `N+1` square. Hence `n` and `f` have the same power of two. For each prime `p|s`, it divides `N+1` exactly when the power of two dividing its order is `2ᴸ`. Otherwise its order divides `n/2` and it belongs to `N−1`. The product of the assigned primes has to satisfy the two congruences and be a proper nontrivial divisor of `s`. This excludes 78 candidates.

**Order divisible by five.** Write `N=10^(n/5)`. The two factors `N−1` and `A=N⁴+N³+N²+N+1` are coprime since their gcd divides five. Both are nonsquare, the first by its residue modulo four, the second by its location strictly between the squares of `N²+N/2` and `N²+N/2+1`. The second factor is one modulo eight, two modulo three, and one modulo five. Its squarefree part therefore must be a proper nontrivial divisor of `s` satisfying exactly the same congruences as `d` above. Seven more candidates fail this test.

**Exponent divisible by three.** This case is forced by either `3|f` or `3|s`. For the second assertion, if three did not divide `n`, the quotient `(10ⁿ−1)/9=1+10+⋯+10ⁿ⁻¹` would be nonzero modulo three. This would give valuation exactly two, excluding three from the squarefree part. Put `N=10^(n/3)` and `A=(N²+N+1)/3`. Since `N≡1 (mod 9)`, the integer `A` is one modulo three and coprime to `3(N−1)`. It is three modulo eight, and two modulo five. Consequently its squarefree part must be a divisor of `s` congruent to 19 modulo 24 and to 2 or 3 modulo five. This eliminates ten further candidates.

**The last candidate.** The unrejected integer is `s=239`, a prime with `ord₂₃₉(10)=7`. An even exponent is impossible since the two nonsquare coprime factors `10^(n/2)±1` would have prime squarefree product. Write `n=7k` with `k` odd. At `n≥15` this gives `k≥3`. Set `N=10ᵏ`. The factors `N−1` and `A=1+N+⋯+N⁶` are coprime, since their gcd divides seven and ten has even order six modulo seven. The first factor is seven modulo eight and is not square, so `A` would have to be a square.

Put `P=N³+N²/2+3N/8+5/16`. Squaring gives the same coefficients as `A` in degrees three through six, and coefficients strictly between zero and one in degrees zero through two. Hence

```
0 < A−P² < 1+N+N² < N³/(N−1),
0 < √A−P < 1/(2(N−1)).
```

For even `N` the integer `16P` is odd. Since `N≥1000`, the upper bound is less than `1/16`, too small for `√A` to reach the next integer. This completes the unbounded cases.

## Checking the remaining widths

Widths through 100 have an existing complete endpoint screen. For `3≤n≤14` and `mn>100`, the checker tests every candidate `s` by exact integer division and integer square root. The only possibilities for `(m,n,w,s)` are

```
(33,4,132,1111), (34,3,102,111), (35,3,105,111), (36,3,108,111).
```

At `n=1,2` every width under consideration is at most 72. For the four exceptional widths the new file `four-widths.json` supplies complete factorizations of `10ʷ−1`, together with recursive Lucas primality certificates. The established endpoint checker verifies all 160 primes and all four products, then constructs the cyclic difference block from each possible input residue. None of its 534 candidates gives a nonconstant solution. The constant case is handled separately by the existing constant-block descent.

Run `python3 -I check_small_grids.py` for the finite cases in this proof. From the W125 worker directory, run the following to independently reproduce the four additional full-width exclusions.

```sh
python3 -I h2-screen/replay_periods.py runs/a087597/cyclic-turns/four-widths.json /tmp/w125-four-endpoints.json
```

The matching output is `four-direct.json`. The verifier's list of untested widths refers to that four-width input file. The separate original 1–100 input covers its own complete range. [Independent source and original width certificates](https://github.com/tharunekam/math-work/tree/50d14f9f5a54ab7f22671e5e81901386a48f21f1/research/math-fleet/workers/w125/h2-screen)
