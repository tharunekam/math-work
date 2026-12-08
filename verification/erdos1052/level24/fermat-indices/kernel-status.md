# Kernel-checked components of the prime-count proof

Let `X = 53^(2^k)`. For each listed odd index d, the integer coefficient list represents Φ₂d. The indices are 1, 5, 7, 19, 25, 37, 49, 53, 83, 95, 97, 101, 109, 113 and 185.

| Result | Lean declaration |
| --- | --- |
| For each listed d and every integer x, the factors indexed by the divisors of d multiply to xᵈ+1. Each has constant term 1 and first nonconstant coefficient ±1. | `Level24CyclotomicValues.component_product`, `component_shape` |
| All 14 listed pairs (d,q) satisfy q ∣ Φ₂d(X)+1 at k=24. The shared divisor 31 works for both d=19 and d=95 at every positive even k. | `Level24CyclotomicValues.successor_dvd`, `shared_successor31` |
| At any positive power of a base p>3, a polynomial with constant term 1 and first nonconstant coefficient ±1 cannot evaluate to a nonempty product of distinct 2pᵐ−1 with m positive. This applies directly to every listed Φ₂d(X) at every dyadic level. | `Level24CyclotomicValues.no_pure_successor_product`, `repeated53_obstruction` |
| The common **odd** component (53ᵉ+1)/2 cannot be a product of 2·53ᵐ−1 for positive e and positive m. The list may be empty and exponents may repeat. | `Common53Successor.common_component_obstruction`, `common_component_obstruction_int` |
| For all u,k ≥ 0, 53ᵘ ≡ 1 modulo 2ᵏ⁺² exactly when 2ᵏ divides u. If u=2ᵏ(2j+1), then the exponent of 2 in 53ᵘ−1 is exactly k+2. | `Power53Order.period_iff`, `odd_multiple_exact_v2` in `Power53DyadicPeriod` |

The dyadic-period extension imports the [level-18 worker's order lemma](../../level18-seed/stage2/Power53Order.lean). The [polynomial source](../../../../lemmas/Level24CyclotomicValues.lean) checks its coefficient identities by multiplying integer polynomials. The separate [arithmetic verifier](verify_cyclotomic.py) constructs the same polynomials by exact monic division and checks primality and the terminal successor paths.

To reproduce the [kernel receipt](polynomial-kernel.json), run `python3 -I verification/erdos1052/level24/fermat-indices/replay_polynomials.py` from the repository root with the pinned Lean 4.33.1 x86-64 Linux binary on PATH. The script builds all nine modules in a fresh temporary directory, imports the four new modules in their respective audits, and checks the fourteen concrete examples against [the certificate](cyclotomic.json).

The [general lower bound](cyclotomic.md) still needs Lean proofs of the first nonconstant coefficient for arbitrary odd d, the choices of disjoint outside primes, and the resulting count under the unitary-perfect hypotheses. The arithmetic work here supplies the local polynomial and common-factor arguments used in that proof.
