# The squarefree part retains the full decimal period

For a positive integer `N`, let `sf(N)` denote the product of its primes of odd valuation, with `sf(1)=1`. Write `sₙ=sf(10ⁿ−1)`. The following statements hold for every positive `n`, using `ord₁(10)=1`.

1. The multiplicative order of ten modulo `sₙ` is exactly `n`.
2. At least `Ω(n)` distinct primes other than three divide `sₙ`, where `Ω` counts prime factors with multiplicity.

In particular `n|φ(sₙ)` and `sₙ≥n+1` for `n≥2`. The number `sₙ` uniquely determines the index `n`. The result uses the classical theorem of Ljunggren on square repunits.

## Proof

Induct on `n`. At `n=1` the squarefree part of 9 is 1. For `n>1`, let `ℓ` be its smallest prime divisor, `t=n/ℓ`, `M=10ᵗ`, and `F=1+M+⋯+M^(ℓ−1)`. Then `10ⁿ−1=(M−1)F` and `gcd(M−1,F)=gcd(M−1,ℓ)`.

If `ℓ≥5`, this gcd is 1. Indeed, five cannot divide `M−1`. For `ℓ>5`, divisibility would make the order of ten modulo `ℓ` divide both `t` and `ℓ−1`. These two integers are coprime by minimality of `ℓ`, whereas order one would require `ℓ|9`. The factor `F` is nonsquare. Ljunggren's theorem states that for positive `x>1,k>2` the only square values of `(xᵏ−1)/(x−1)` occur at `(x,k)=(3,5),(7,4)`. Here `M` is a positive power of ten. Also `3∤F` since `M≡1 mod 3` and `ℓ≠3`. [Ljunggren's theorem, restated as Lemma 4 of *Odd repdigits to small bases are not perfect*, Integers 12 (2012)](https://math.colgate.edu/~integers/m34/m34.pdf)

For `ℓ=2` the factors are coprime because `M` is even. The factor `F=M+1≡2 mod 3` is nonsquare and is prime to three.

For `ℓ=3`, write `F=3G`. Writing `M=1+3a` shows that `F=3(1+3a+3a²)`, so `3∤G` and `gcd(M−1,G)=1`. Since `t` is odd, either `t=1` and `G=37≡5 mod 8`, or `t≥3` and `G≡3 mod 8`. Thus `G` is nonsquare. The factorization in this case is `3(M−1)G`, whose two displayed factors are coprime.

In every case the primes other than three of odd valuation in `M−1` retain that valuation in `10ⁿ−1`. At least one fresh prime `r≠3` has odd valuation in the other coprime factor, hence in `10ⁿ−1`. It divides `M^ℓ−1` and does not divide `M−1`, so `ordᵣ(M)=ℓ`. This also proves the prime-count claim by induction.

Write `d=ordᵣ(10)`. The power-order formula gives `d/gcd(d,t)=ℓ`, so `vℓ(d)=vℓ(t)+1=vℓ(n)`. The surviving primes of `sₜ` already supply order `t` by induction, since removing three cannot change the order of ten. Hence `ord_{sₙ}(10)` is divisible by both `t` and the full `ℓ`-part of `n`. It is a multiple of `n`; it divides `n` because `sₙ|10ⁿ−1`. This proves the order identity.

## All indices with squarefree part at most one million

For `n≥3`, reducing `10ⁿ−1=sₙ z²` modulo eight and five gives `sₙ≡7 mod 8` and `sₙ≡1 or 4 mod 5`. There are 42,236 squarefree integers up to one million in these classes. For each such `s`, the theorem determines its only possible index `n=ordₛ(10)`. Reject a candidate if `s(10ⁿ−1)` is a quadratic nonresidue at any test prime. The four remaining candidates pass the exact integer-square test.

| Index n | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: |
| Squarefree part | 111 | 1,111 | 11,111 | 111,111 |

Consequently **every index `n≥7` has `sₙ>1,000,000`**. The bound covers arbitrarily large indices. The other two initial values are `s₁=1,s₂=11`. The Python replay uses trial-division sieving, exact modular orders and integer square roots. Run `python3 -I squarefree-order-replay.py` and compare its output with `squarefree-order-receipt.json`.

## Consequences for the registered A087597 two-block construction

Let `w` be the primitive width of a nonconstant H2 upper word. For each of the signs, rotate its weighted digit jumps into the shortest containing arc of `h` consecutive positions. Its resulting integer sum `U` satisfies `1≤U≤10ʰ−1`. The endpoint divisibility gives `s_w|U`. Thus **`w+1≤10ʰ−1`**, or `h≥ceil(log₁₀(w+2))`. In addition, `h≥7` for every `w≥7`: neither sign can be supported on six consecutive digits. These assertions apply separately to rises and falls. [Signed-jump divisibility](RESULT.md) · [Cyclic span argument](SPAN.md)

If the sign is supported in a coset of size `m` inside `w=mn` positions and its total amplitude is `T`, then `sₙ|rad(mT)`, where `1≤T≤9m`. For `n≥2`, this gives `n+1≤mT≤9m²` and hence **`w≤9m³−m`**. The same numerical width inequality holds for `n=1` directly. In particular `m>(w/9)^(1/3)`. For `m≤333` one has `9m²<10⁶`, so the only possible spacings are `n≤6`. These are conditions for a witness to the registered sufficient construction. The catalogue infinitude problem remains open. [Grid divisibility](GRID.md)
