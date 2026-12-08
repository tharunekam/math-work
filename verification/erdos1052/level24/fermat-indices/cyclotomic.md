# Distinct prime successors of cyclotomic factors in the repeated-53 case

Let `n` be unitary perfect, let 53 be its unique repeated odd prime, and write `a = v₂(n) ≡ 2 (mod 4)` and `v₅₃(n) = 2ᵏt` with `k ≥ 2` and `t` odd. Set `X = 53^(2ᵏ)`, `R = (Xᵗ+1)/2` and `B = 2ᵃ+1`. Write `τ(t)` for the number of positive divisors of `t` and `ω` for the number of distinct prime divisors.

For each divisor `d | t`, a different prime `q | R` supplies an odd prime `s | (q+1)/2` outside `R`, `B` and `{3,5,53}`. The primes `s` can all be chosen distinct. Consequently `ω_odd(n) ≥ 2τ(t)+4` and `a ≥ ω_odd(n)`. At `k = 24`, twelve individual cyclotomic factors must split under their divisibility conditions. Two further factors cannot both be prime when `95 | t`.

| Divisor of `t` | At least this many distinct primes in `R` | Lower bound on both `ω_odd(n)` and `a` |
| ---: | ---: | ---: |
| 25 | 5 | 12 |
| 49 | 5 | 12 |
| 95 | 6 | 14 |
| 185 | 7 | 15 |

## A separate successor for every divisor

The unitary divisor identity is `∏(1+p^vₚ(n)) = 2n`, with one factor for each prime `p | n`. Hence `R | n` and `B | n`. Since `X ≡ 1 (mod 4)`, `R` is odd. It is coprime to 53 and therefore squarefree. Since `k ≥ 2`, `X ≡ 1` modulo 3 and 5, so `R` is coprime to both. The binary component `B` supplies 5, and `5+1` supplies 3. Both are simple primes of `n`.

The identity `Xᵗ+1 = ∏_{d | t} Φ₂d(X)` partitions `R` into the common factor `C₁=(X+1)/2` and the odd factors `C_d=Φ₂d(X)` for `d>1`. All exceed one. Indeed, each complex root of a cyclotomic polynomial has absolute value one, so its distance from the real number `X` is at least `X−1`. Their prime divisors are disjoint by squarefreeness of `R`. W154's [cyclotomic supplier lemma](../../../../research/math-fleet/workers/w154/valuation53/UnitaryCyclotomicSuppliers.lean) already provides a distinct prime in each factor.

Every prime `q | R` divides a square plus one, hence `q ≡ 1 (mod 4)` and `S_q=(q+1)/2` is odd and greater than one. It divides `n` by the ordinary prime component `q+1`. Suppose every `q | C_d` has `S_q` a power of 53. Write `q=2·53ᵘ−1` with `u≥1`. For `d=1`, their product is `±1` modulo 53, whereas `C₁ ≡ 1/2 (mod 53)`.

For `d>1`, put `h=d/rad(d)`, where `rad(d)` is the product of its distinct prime divisors. The constant term of `Φ₂d(Z)` is 1, and its first nonconstant term is `αZʰ`, with `α=±1`. Indeed, in the Möbius product `∏_{j | 2d} (1−Zʲ)^μ(2d/j)`, the smallest `j` with nonzero exponent is `h`, and its coefficient is `−μ(rad(2d))`. Consequently the first nonzero base-53 digit of `C_d−1` has residue `α`, at position `2ᵏh`.

On the other hand, `C_d ≡ 1 (mod 53)` implies an even number of factors `2·53ᵘ−1`. Their exponents are distinct because `C_d` is squarefree. If `m` is the least exponent, expansion of their product gives `C_d ≡ 1−2·53ᵐ (mod 53^(m+1))`. Its first nonzero digit after subtracting 1 has residue `−2`, which differs from both `1` and `−1` modulo 53. This contradiction gives a prime `s≠53` dividing some `S_q` in every sector.

Such an `s` is simple. It cannot divide `R` or `B`, since the distinct unitary components for `q` and for 53 or 2 would then supply `s² | n`. The same argument excludes 3 and 5 using the 5 and binary components. If two chosen `q` supplied the same `s`, their two components would again supply its square. This proves the asserted disjointness.

There is one further odd prime in `B` outside `{3,5,53}`. The components for 3, 5 and 53 contribute at least `2+1+1` to `v₂(2n)`, giving `a ≥ 3`. The integer `B` is coprime to 3 and contains 5 exactly once. If `B=5·53ᵘ`, then `B ≡ 2 (mod 3)` forces `u` even. This gives `B ≡ 5 (mod 8)`, whereas `2ᵃ+1 ≡ 1 (mod 8)`. The additional ordinary prime of `B` is disjoint from `R` and the selected successors by the same component argument. Counting the primes of `R`, the `τ(t)` outside successors, and these four further primes proves `ω_odd(n) ≥ ω(R)+τ(t)+4`. Finally each odd-prime component is even, and the component `3+1` contributes a second factor of 2, so `a+1 ≥ ω_odd(n)+1`.

## The level-24 split witnesses

For the following rows put `k=24` and assume `d | t`. If `C_d` were prime, its component `C_d+1` would divide `2n`. The first prime below divides `C_d+1`. Each subsequent arrow means that the next ordinary prime divides the preceding prime plus one. A terminal square forces a repeated odd prime different from 53. A shared 3 or 5 receives a second copy from the independent factor `5+1` or `B`, respectively.

| `d` | Successor path | Obstruction |
| ---: | --- | --- |
| 5 | 1949 | `25 ∣ 1950` |
| 7 | 87299 | `25 ∣ 87300` |
| 25 | 3559 → 89 | `9 ∣ 90` |
| 37 | 3700097 | `9 ∣ 3700098` |
| 49 | 2617 → 17 | `9 ∣ 18` |
| 53 | 149867 | `9 ∣ 149868` |
| 83 | 47 | `3 ∣ 48` |
| 97 | 4937 | `3 ∣ 4938` |
| 101 | 2447 | `9 ∣ 2448` |
| 109 | 4909 | `5 ∣ 4910` |
| 113 | 3209 | `3 ∣ 3210` |
| 185 | 619 | `5 ∣ 620` |

When `95 | t`, both `Φ₃₈(X)` and `Φ₁₉₀(X)` are `−1 (mod 31)`. If both were prime they would be distinct by squarefreeness of `R`. Their unitary components would then give `31² | n`. At least one splits. Thus the sector counts for 25 and 49 are each `1+2+2`, for 95 they are at least `1+2+3` (last two sectors together), and for 185 they are at least `1+2+2+2`. These are lower bounds on prime counts, without excluding any of those four multipliers.

The shared prime 31 works for every even `k ≥ 2`. Successive residues `53^(2ᵏ) mod 31` starting at `k=1` are `19,20,28,9,19`, so the even levels give 20 and 9. Both `Φ₃₈` and `Φ₁₉₀` take the value 30 modulo 31 at each of these two residues. At level 26, for example, `95 | t` gives at least five distinct primes in `R` and at least thirteen odd primes in `n`.

For these concrete `d>1`, the certificate also checks `Φ₂d(X) ≠ 0 (mod p)` for all primes `p | 2d`, and `Φ₂d(X) ≡ 1 (mod 53)`. Any `q | C_d` therefore has `ord_q(X)=2d`: in characteristic `q` the polynomial `Z^(2d)−1` has simple roots, so a root of `Φ₂d` cannot belong to any proper-divisor factor. Since `X=53^(2²⁴)`, this gives `ord_q(53)=2²⁵d`, and in particular `2²⁵d | q−1`. For `q | C₁` the order is `2²⁵` directly. The separate [finite prime search](README.md) bounds the least common-sector prime. None of the structural counts uses a numerical search cutoff.

## Replay

Run `python3 -I verify_cyclotomic.py` from this directory. The checker constructs the integer cyclotomic polynomials by exact monic division, evaluates the [residues](cyclotomic.json) by modular exponentiation, proves primality of every numerical witness by trial division, and checks the paths, exceptional primes and four count applications. The uniform result above is a mathematical proof. The replay checks the finite arithmetic.
