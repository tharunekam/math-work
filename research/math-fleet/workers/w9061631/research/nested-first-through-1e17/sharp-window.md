# A sharp first-divisor window through 10¹⁷

For each of the 136,896 nonunit integers in the registered Sierpiński 25-mask progression through 10¹⁷, there are positive integers `x,q` with
```text
0 < F = 5x − p ≤ 179,      q ∣ x,      F ∣ q + 1.
```
This gives the first alternative of the weighted-divisor problem with the second divisor equal to one. Every input satisfies `p ≡ 1 (mod 5)`, so there are 36 possible denominators, indexed by the gaps 4, 9, …, 179. They are the first 36 integers strictly above `p/5`.

The unique input requiring the full window is `p = 8,052,743,820,581,461`. Its final row gives `F = 179`, `x = 1,610,548,764,116,328`, and `q = 245,766`. The largest supplied gap on the other 136,895 inputs is 149. The lower bound concerns this exact divisor criterion. Other divisor choices in the original problem and other Egyptian representations have their own minimum denominators.

## Checking the upper bound

The rows in `sharp-offset.csv.gz` are ordered by progression index `k`. Reconstruct `p = 278460 k + 1`, `x = (p + F)/5`, `v = x/q`, and `s = (q + 1)/F`. Both divisions are exact. The three denominators
```text
x,   y = s p v,   z = q y
```
are strictly increasing and satisfy `5xyz = p(xy + xz + yz)` on every row. The previous two-wheel census fixes the list of inputs in `first-through-1e17.csv.gz`. The normalized sharp CSV has 3,197,472 bytes and SHA-256 `5a2537022e4caf3a70f452879127c08b9f42c844d175a02da8a80dd903fde618`.

## Checking sharpness

For the exceptional input, `sharp-offset.json` gives a complete prime factorization of each of the 35 smaller candidate denominators. A recursively checkable Lucas certificate proves primality at each of the 186 distinct nodes. Each certificate supplies the factorization of `n−1` and a base whose multiplicative order is exactly `n−1` modulo `n`. The verifier reconstructs all 650 divisors of the 35 denominators and tests `q ≢ −1 (mod F)` for each. The gap-179 row supplies the matching upper bound.

```sh
python3 verify-sharp.py first-through-1e17.csv.gz sharp-offset
node bounded-first.mjs first-through-1e17.csv.gz regenerated
python3 verify-sharp.py first-through-1e17.csv.gz regenerated
```

The generator uses small-prime trial division to find positive witnesses, then fully factors all candidate denominators needed for the remaining inputs. The independent verifier checks the actual witnesses and prime certificates with arbitrary-precision integer arithmetic. Gzip implementations may encode identical CSV bytes differently. The checks compare the decompressed CSV.
