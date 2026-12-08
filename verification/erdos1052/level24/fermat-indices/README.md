# A mandatory prime and a disjoint factor at dyadic level 24

Let `n` be unitary perfect. Suppose its only repeated odd prime is 53, its binary exponent `a = v₂(n)` is 2 modulo 4, and its exponent of 53 is `e = 2^24 t` with `t` odd. Set

```text
M = 2^25
F = (53^(2^24) + 1) / 2
R = (53^e + 1) / 2
B = 2^a + 1.
```

There is a prime `p | F` with `v₂(p−1) = 25` and quadratic character `(p/53) = −1`. Its odd successor `S = (p+1)/2` is squarefree and coprime to `15 · 53 · R · B`. In particular,

```text
15 · 2^a · 53^e · R · S  divides  n.
```

The relevant prime exceeds 6,710,886,400,000,001. The result applies to every odd multiplier `t`, including 1, 5 and 7. It supplies necessary factors and a lower bound in this family. Finiteness remains open.

## The binary congruence

Odd-power factorization gives `F | R`. The unitary divisor identity expresses `2n` as the product of `1 + r^vᵣ(n)` over the prime divisors `r` of `n`. Thus the odd integer `R` divides `n`. It is coprime to 53. Every prime divisor of `R` is therefore simple in `n`, so `R` and `F` are squarefree.

For any prime `q | F`, the multiplicative order of 53 modulo `q` is exactly `2^25`. Its `2^24`th power is minus one and its `2^25`th power is one. Hence `q = 1 + M j` for an integer `j`. Expanding the squarefree product for `F` modulo `M²` gives `F ≡ 1 + M Σj`. Repeated squaring gives

```text
53^(2^24) mod (2M²) = 1945467378204673
F mod M²              = 972733689102337
Σj mod M              = 28989723.
```

The index sum is odd. An odd number of primes therefore have odd `j`. The parity also follows without computing the residue. In the difference of squares factorization of `53^(2^24)−1`, the factors `53−1` and `53+1` supply two and one factors of 2 respectively. Each of the 23 factors `53^(2^i)+1` for `1 ≤ i ≤ 23` supplies one. This gives `v₂(F−1) = 25`.

## Why the successor is disjoint

Choose a prime `p | F` with odd `j`. Euler's criterion gives `(53/p) = −1`, because `53^((p−1)/2) ≡ (−1)^j` modulo `p`. Since 53 is 1 modulo 4, quadratic reciprocity gives `(p/53) = −1`. Minus one is a square modulo 53, so `p` cannot be minus one modulo 53. Therefore `53 ∤ S`. Also `p ≡ 1 (mod 4)`, so `S` is odd. The unitary factor `p+1` gives `S | n` because `p` is simple. Thus `S` is squarefree.

The binary factor `B` is divisible by 5 since `a ≡ 2 (mod 4)`. This forces 5 to divide `n` simply, and the factor `5+1` then forces 3 to divide `n` simply. The prime `p` is larger than 5. Neither 5 nor 3 can also divide `S`, since that would supply a second copy from a distinct unitary factor. In particular, `p ≡ 1 (mod 3)`.

The product of the distinct `p` and 53 components divides `2n`, so `SR | 2n`. Any common prime of `S` and `R` would have its square in `n`, contradicting simplicity. Applying the same argument to the `p` and 2 components gives `gcd(S,B) = 1`. Finally, `R` is coprime to 3 and 5 because `e` is a multiple of 4, giving `R ≡ 1` modulo both. The coprime divisors `15`, `2^a`, `53^e`, `R` and `S` yield the claimed product.

The [first scan](scan-1-350000.txt) checked every prime candidate `q = 1 + Mj` for `1 ≤ j ≤ 350000`. Together with the [remaining intervals](../README.md), it checked every such prime through `j = 200000000`. None divided the pure numerator. This lower bound uses a finite computation. The existence, binary congruence and disjointness conclusions do not depend on that search.
