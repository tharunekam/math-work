# A distinct outside successor for every seed in a small sector

Let `k ≥ 2`, `d` be positive and odd, `N = 2ᵏ`, and `C = 53^(2^(k−2))`. If `2^(4d) < C`, then for each odd prime `p ∣ 53^(Nd)+1`, the integer `(p+1)/2` has a prime divisor different from 53. For `d=1` the size hypothesis holds already at `k=2`, since `16<53`.

The order of `53ᵈ` modulo `p` is `2^(k+1)`: its `N`th power is `−1` and its `2N`th power is 1. Thus `2^(k+1) ∣ p−1`. In particular `(p+1)/2` is odd and exceeds one. If it had no prime divisor other than 53, write `p=2·53ˢ−1` with `s ≥ 1`. Then `2ᵏ ∣ 53ˢ−1`. The identity `v₂(53ˢ−1)=2+v₂(s)` follows by raising 53 to the odd part of `s` and repeatedly using the difference of squares; at each doubling the extra factor is 2 modulo 4. Consequently `2^(k−2) ∣ s`, so `p=2Cʲ−1` for some `j≥1`.

Write `4d=uj+r` with `r<j`. Modulo `p`, the equalities `2Cʲ≡1` and `C^(4d)≡−1` imply `p ∣ Cʳ+2ᵘ` after multiplication by `2ᵘ`. Yet `2ᵘ ≤ 2^(4d) < C`, so `0 < Cʳ+2ᵘ ≤ C^(j−1)+(C−1) ≤ Cʲ < p`. This contradiction excludes the pure 53-power successor.

At level 24, `C=53^(2²²)>2^(5·2²²)`, so this applies to all odd `d ≤ 5,242,880`. If `d ∣ t`, each prime in the sector indexed by `d` divides `53^(Nd)+1` and therefore has an odd successor other than 53. The ordinary unitary component of `p` supplies such a successor to `n`. Distinct `p` give distinct successors: equal successors would occur twice in `2n`, contrary to the repeated-odd-prime hypothesis. The same argument excludes the 3 supplied by 5, the 5 supplied by the binary component, and all prime factors of the binary and 53 components. These exclusions use the existing hypotheses of the outside-prime count, including `v₂(n) ≡ 2 (mod 4)`.

The common sector now splits at level 24. For `25,49,95,185` dividing `t`, the previous proved splits plus the common split give respectively at least `6,6,7,8` distinct seed primes in sectors indexed by divisors of those quantities. Each of these primes supplies a separate outside successor. Adding the four primes from the existing count (3,5,53 and an additional binary-component prime) yields `ωodd(n) ≥ 16,16,18,20` respectively, and then `v₂(n) ≥ 18,18,18,22` after rounding to 2 modulo 4. For arbitrary odd `t` the common split gives `ωodd(n) ≥ ω(R)+τ(t)+5 ≥ 2τ(t)+6`. If the size condition holds for `d=t` itself, then `ωodd(n) ≥ 2ω(R)+4`, where `R=(53^(Nt)+1)/2`.

## The pure, fivefold, and sevenfold cases

At level 24, if t = 1 the common sector has at least two distinct primes. If t = 5 or 7, the common sector and the [previously certified sector for 5 or 7](../fermat-indices/cyclotomic.md) each have at least two. All three multipliers meet the size bound. Therefore 2ω(R)+4 gives at least 8, 12, and 12 distinct odd prime factors, respectively. Rounding to 2 modulo 4 gives lower bounds of 10, 14, and 14 on v₂(n). The existence of a unitary-perfect number in each case remains open.

The [dyadic bridge](../../../../lemmas/SectorSuccessor53.lean) passed the [pinned compiler and kernel](dyadic-kernel.json). The [Mathlib replay](https://github.com/tharunekam/math-work/actions/runs/48009230728) checks the prime-order and outside-prime conclusions against the upstream pin.

The [native Lean receipt](native-mathlib.json) records the seven source blob identities, Lean 4.33.1, pinned Mathlib, and the successful independent `leanchecker -v UnitarySmallSectorSuccessor` replay. The public stride and outside-prime theorems use only `propext`, `Classical.choice`, and `Quot.sound`.
