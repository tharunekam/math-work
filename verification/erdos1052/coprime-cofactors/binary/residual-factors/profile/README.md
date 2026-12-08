# Forced ordinary prime divisors from the abundance product

Let `n` be unitary perfect. Assume that 53 is its unique repeated odd prime divisor, that `13 | n`, that `a = v₂(n) ≥ 64` satisfies `a ≡ 2 (mod 4)`, and that `e = v₅₃(n) ≥ 16`. An ordinary prime here is an odd prime divisor of exponent one.

* The primes 127, 211 and 421 all divide `n`.
* Exactly one of 3301 and 3391 divides `n`. Exactly one of 6781 and 8191 divides `n`.
* If `6781 | n`, then 13567, 53887 and 524287 also divide `n`. In that branch 3391 divides `n` because `6782 = 2 · 3391`.
* Consequently at least one of 8191 and 524287 divides `n`. If `e` is even, for each such divisor `r` there exists an ordinary prime divisor `s` of `n` with `r | s+1` and `s ≥ 2r−1`.

These implications apply, in particular, when a separate argument forces a sufficiently large even exponent on 53. They do not settle existence of the original unitary perfect number.

## Arithmetic reduction

Unitary perfection gives `2n = (2ᵃ+1)(53ᵉ+1) ∏(q+1)` over ordinary prime divisors `q`. Since `a ≡ 2 (mod 4)`, 5 divides the first factor, so 5 divides `n`. Then 3 divides `5+1` and 7 divides `13+1`, giving the four ordinary primes 3, 5, 7, 13. The respective suppliers of 5, 3 and 7 are already fixed. Each ordinary divisor can appear in at most one factor on the right because its valuation in `2n` is one. The four known ordinary primes contribute `(4/3)(6/5)(8/7)(14/13) = 128/65`. Thus the product `P` of `1+1/q` over the remaining ordinary primes satisfies

```text
65 · 2^64 · 53^16
──────────────────────────────  ≤ P = (65/64)/((1+2^(−a))(1+53^(−e))) < 65/64.
64 · (2^64+1) · (53^16+1)
```

Each factor bounds its prime by `q>64`. Since `q+1` divides `2n` and cannot supply 3, 5 or 7 again, it has the form

```text
q+1 = 2^i · 53^j · ∏r,    i≥1, j≥0,   q≡1 (mod 3), q≢4 (mod 5), q≢6 (mod 7).
```

The ordinary children `r` are distinct divisors of `n`. Each equals 13 or exceeds 64, each is less than `q`, and each is 1 modulo 3. In particular `i+j` is odd. These conditions are necessary throughout.

## Finite candidate enumeration and tail

For `Y=10^12`, construct a superset `S` of every allowed ordinary child up to `Y`, including 13. For every possible product of previously discovered distinct children, enumerate the powers of 2 and 53 giving `q+1≤Y+1`. Test primality by trial division through the square root. Reject a transitive child closure if two suppliers own the same ordinary prime or its known ordinary abundance product already reaches 65/64. Include the base edge from 13 to 7 during these checks. The generator processes an empty child set separately. It processes each nonempty set when its last child in queue order is dequeued, combining that child with subsets of earlier ones. The child inequality gives a strong induction on a true prime, so every true prime up to `Y` is covered regardless of discovery order. This gives 1513 primes including 13. Each generated prime has a unique child list by unique factorization. Candidate generation and the small-monomial enumeration use exact integers within the JavaScript safe-integer range. All abundance calculations, including rounding and strict inequalities, use BigInt.

An independent sharper estimate is available in [the large-prime tail certificate](../tail/README.md), commit `cec9e693b57a4187ed071487270f3b3b3fdad0ba`. The executable here proves the sufficient bound `t₀=7/125000000` directly. Let

```text
A = ∑_{i≥1,j≥0,i+j odd} 2^(−i) 53^(−j) = 5671/8424,
K = A ∏_{r∈S}(1+1/r),                 Q = 2^90.
```

The expansion of `K` sums the weights `1/d` over all monomials `d=2^i 53^j ∏r` with ordinary factors in `S`. Bound `QK` from above by rounding up at each multiplication. Sum `floor(Q/d)` for each such monomial `d≤Y+1`. The resulting difference bounds `Q` times the total weight above `Y+1`, when there is no child above `Y`. The replay finds 8302 possible subsets with least monomial at most `Y+1` before enforcing parity, and 28079 monomials satisfying parity. It obtains

```text
QK ≤ U = 922754517022222955190821819
small scaled mass ≥ L = 922754499505309600052898613
U−L = 17516913355137923206.
```

For an actual support, order its primes greater than `Y` increasingly. If the sum of reciprocals before the next prime is `t<1`, every child needed through the next prime is among those previous large primes or in `S`. Products involving at least one large child have total weight at most `K·t/(1−t)`, since the product of `1+1/r` over the previous large children is at most the geometric sum `1/(1−t)`. Distinct primes give distinct denominators `q+1`. Using `1/q ≤ ((Y+1)/Y)/(q+1)`, the reciprocal sum through the next prime is at most

```text
((Y+1)/Y) · ((U−L)/Q + (U/Q) · t/(1−t)).
```

This monotone expression at `t=t₀` is strictly below `t₀`, as the positive integer `inductionSlack` in the receipt certifies after clearing denominators. Induction from zero proves that the entire large-prime reciprocal sum is at most `t₀`. Its abundance product is therefore at most `1/(1−t₀)`.

## Branch certificates

Each row in the receipt assumes the primes in `required` divide `n` and the primes in `forbidden` do not divide `n`. For the required support take all forced descendants. Remove candidates whose closure meets a forbidden prime, conflicts with a fixed supplier or would already exhaust the upper abundance limit together with the fixed support.

At each search node, `n/d` is the exact product of the selected extra ordinary factors. A node closes above when `64n≥65d`. For a lower-limit contradiction, multiply `n/d` by every remaining candidate factor and the tail factor `1/(1−t₀)`, rounding upwards after each step on the grid of denominator `2^100`. If this upper bound is below the displayed lower limit for `P`, the node closes below. Otherwise branch on the smallest remaining prime through `10^7`. Excluding it also excludes every prime requiring it as a descendant. Including it deletes every candidate with a conflicting supplier. Smaller ancestors have already been selected, or their exclusion has removed the candidate. Larger candidates through `10^12` are still counted in every upper bound. A nonclosed node without another decision prime is a replay failure. All 13 rows have zero unresolved leaves.

| Required | Forbidden | Nodes | Above | Below |
|---|---|---:|---:|---:|
| — | 127 | 9 | 2 | 3 |
| — | 211 | 5 | 1 | 2 |
| — | 421 | 9 | 2 | 3 |
| — | 3301, 3391 | 19 | 4 | 6 |
| 3301, 3391 | — | 1 | 0 | 1 |
| — | 6781, 8191 | 23 | 5 | 7 |
| 6781, 8191 | — | 17 | 4 | 5 |
| 6781 | 127 | 9 | 2 | 3 |
| 6781 | 211 | 5 | 1 | 2 |
| 6781 | 421 | 9 | 2 | 3 |
| 6781 | 13567 | 23 | 6 | 6 |
| 6781 | 53887 | 35 | 6 | 12 |
| 6781 | 524287 | 77 | 11 | 28 |

## Ordinary supplier for a forced Mersenne divisor

For `r=8191=2^13−1` or `r=524287=2^19−1`, trial division proves primality and the order of 2 modulo `r` divides the odd number 13 or 19. An odd-order subgroup does not contain −1, so `r` cannot divide `2ᵃ+1`. If `e` is even, `53ᵉ` is a square, and −1 is a quadratic nonresidue modulo `r ≡ 3 (mod 4)`. Hence `r` cannot divide `53ᵉ+1` either. Since `r | 2n`, some ordinary factor `s+1` must supply it. Both primes are odd, and `s+1` is even, yielding `s≥2r−1`. The ordinary valuation of `r` makes this supplier unique.

## Replay

```sh
node verify.mjs > replay.json
diff -u receipt.json replay.json
node verify.mjs --primes | sha256sum
```

The prime list is ascending decimal, one value per line including the final newline. Its SHA-256 is `6003d5346e4d347e8f53d9b57878fd0756c281d8d213de9324632c83f915260f`. The certificate is a standalone exact arithmetic replay in JavaScript. Session `sess-20261208-0625-f82c`.
