# The smaller Fibonacci index at a prime-square input

For each prime root `23 ≤ m ≤ 2,000,000`, take `n = m² + 2` and minimize `min(i,j)` over all positive odd primes `p` and all eligible indices satisfying `p + F_i + F_j² = n`. Every legal residual `p ≥ 3` is included. The square-gap bounds from the parent directory play no role in this computation.

| Minimum index | Prime roots | Optimal ordered witnesses |
|---|---:|---:|
| 2 | 148,434 | 818,148 |
| 4 | 485 | 2,002 |
| 5 | 5 | 11 |
| 7 | 1 | 4 |

Of the 148,925 prime roots, 131,378 admit witnesses in both directions with a unit Fibonacci value. Exactly 6,914 require the ordinary Fibonacci value to be the unit among these directions, 10,142 require the squared Fibonacci value to be the unit, and 491 have no unit-axis witness. There are 396,310 ordered witnesses with `i = 2` and 421,838 with `j = 2`. The choice `i = j = 2` gives the composite residual `m²`.

| Root | Minimum index | Optimal witnesses | All unrestricted witnesses |
|---:|---:|---:|---:|
| 152,783 | 7 | 4 | 31 |
| 270,407 | 5 | 2 | 27 |
| 276,091 | 5 | 1 | 28 |
| 1,394,713 | 5 | 1 | 28 |
| 1,410,977 | 5 | 3 | 56 |
| 1,616,597 | 5 | 4 | 33 |

At the unique maximum there are 560 eligible ordered index pairs producing 543 distinct residuals. Exactly 31 are genuine prime witnesses. The 141 ordered pairs with smaller index below seven give 138 distinct composite residuals. Across the six roots in the table, `deep-complete.json.gz` contains every prime witness and a proper prime divisor of every other distinct admissible residual.

## Evidence files

`summary.json` lists every one of the 491 exceptional roots. The corresponding records in `exception-certificates.json.gz` contain all optimal witnesses and the smallest prime divisors of every lower-index residual. Each lower divisor record has the form `[p,d]`, certifying `1 < d < p` and `d ∣ p`. Each positive witness is recorded as `[i,j,p]`.

`index-pairs.txt` records one optimal pair per successive prime root, using its two zero-based base64-alphabet indices. `positive-values.json.gz` contains the 820,293 distinct primes occurring among all optimal witnesses together with all unrestricted witnesses for the six deepest cases. The paired Python and C++ programs use independent iteration orders. The Python program discovers candidate primes using SymPy. The native program uses small-factor and strong compositeness tests to reject candidates, then exhausts every prime divisor through the square root before accepting any prime.

The native replay performed 59,923,375,086 trial divisions. It agreed with the Python pass on the exact positive values, all 148,925 selected optimal pairs, all 491 exceptional roots and each proper divisor for the 27,460 lower-index ordered pairs at those roots. The six deepest roots account for 4,100 eligible ordered pairs and 3,992 distinct residuals when counted separately at each root. Of those pairs, 203 give prime witnesses. The other pairs use 3,795 distinct composite residuals with explicit proper divisors. `verification.json` records counts and input digests.

Run the following from this directory. The native program creates temporary tables with the chosen prefix. `reconcile.py` compares these tables against all published witnesses, exact lower-axis domains, positive prime values, and proper divisors.

```sh
python3 enumerate.py
python3 deep-certificates.py
g++ -O3 -std=c++20 -Wall -Wextra -Werror check-all.cpp -o /tmp/a154258-minimum-index
/tmp/a154258-minimum-index /tmp/a154258-axis > native-counts.txt
python3 reconcile.py /tmp/a154258-axis
```

These bounds restrict the prime root. The universal A154258 statement ranges over arbitrarily large inputs.
