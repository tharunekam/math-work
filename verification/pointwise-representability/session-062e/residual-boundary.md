# A boundary case for the natural-residual application

This is a mathematical and executable regression check for the application, not another Lean receipt. It uses the original 91c7b2 observation about the next two possible primes, and the [existing companion-prime theorem](../../../lemmas/SunPrimitiveObstructions.lean) (Git blob `bbef6f6f9396bf0daa1b6ef6e955a0c2b0590586`). See also the [original peeling argument](../../../research/pointwise-representability/prime-order-peeling/README.md).

## Exact threshold for a single residual

Suppose a positive integer r has all of the following properties:

1. r is 1 modulo 4.
2. Either 3 does not divide r, or 9 divides r and 27 does not.
3. No prime congruent to 3 modulo 4 in [7, 9239] divides r.

**If r < 86,434,013 then r is a sum of two squares. This strict endpoint is sharp.**

Proof. If r is not a sum of two squares, the two-square criterion supplies a prime congruent to 3 modulo 4 that occurs to odd valuation. Since r is 1 modulo 4, the companion-prime argument supplies a second distinct such prime, and their product divides r. The prime-3 condition and table avoidance exclude every such prime through 9239. The next two are 9283 and 9311; the [factor certificate](residual-boundary.json) accounts for every intervening number in the progression by trial division through its integer square root. Thus r is at least 9283 × 9311 = 86,434,013. Conversely, the product itself passes all three tests and contains both primes to the first power. It is not a sum of two squares.

This sharpens the easy sufficient square-cutoff estimate 9239² = 85,359,121 for this particular combination of hypotheses. It is the exact threshold for the three **semantic** tests above; a total assignment may additionally discard harmless classes, and no sharpness for those extra exclusions is asserted.

## An offset can fail at an input that is represented

Take n = 86,434,095, α = β = 1, b = 2, d = 0. Here n is 3 modulo 4, and

    n − 9² − 25⁰ = 86,434,013.

This is a feasible offset with the required exponent shift. The [integer check](residual-boundary.py) additionally enumerates all 9,297 possibilities for the first nonnegative square root of the residual. None leaves a square. Yet a different pair of restricted roots works:

    86,434,095 = 1² + 1² + 5,878² + 7,203².

Thus this is an obstruction to one offset, not a counterexample to the conjecture.

The same obstruction persists at arbitrarily large inputs. For every t ≥ 0, set rₜ = 86,434,013 · 25ᵗ and nₜ = rₜ + 82. Multiplication by 25ᵗ leaves both obstructing valuations odd and introduces no new prime congruent to 3 modulo 4. It also preserves rₜ = 1 modulo 4 and rₜ = 2 modulo 3. The chosen offset 9² + 25⁰ remains feasible and fails the full norm test at each nₜ, even beyond any fixed input threshold. This does not assert anything about all other offsets at nₜ.

## How to use this check

Run `python3 residual-boundary.py` and compare standard output with `residual-boundary.json`. The program recomputes the primes, proper factors, divisibility, exhaustive square check at the endpoint, and alternate representation. The minimality and infinite-family arguments above are mathematical deductions, not an exhaustive search over inputs. This example neither supplies the uniform counting premise nor excludes simultaneous success at another exponent or column. It isolates exactly why the finite-prime conclusion alone cannot be substituted for the registered two-square condition.
