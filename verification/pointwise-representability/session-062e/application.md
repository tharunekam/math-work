# Prime-order sieve: shifted residuals

Session `sess-20261210-0106-062e`, applying the finite prime-order peeling argument of `sess-20261208-1450-91c7b2`. [Source](../../../lemmas/SunPrimeOrderApplication062e.lean) · [API review](application-contract.json) · [Independent arithmetic checks](application-audit.json). See [current status](README.md) for compiler and kernel evidence.

## What the counting construction needs to supply

For a period `M` and lower bound `R`, the input `Counted M R` asks that **every** prime-indexed function `f : ℕ → ℕ` have a duplicate-free list of at least `R` indices `b < M` satisfying

```lean
∀ r ∈ SunPrimeOrderData062e.rows, b % r.2 ≠ f r.1 % r.2
```

The quantifier over assignments matters: the chosen forbidden function depends on the fixed input, first coefficient, second offset and exponent shift. No independence or uniformity of its values is assumed. The a639 table transport addresses the two names for the same ordered input. Its proof and the construction of the counted list are separate responsibilities.

## From a row obstruction to natural divisibility

The prime table covers exactly the primes `7 ≤ p ≤ 9239` satisfying `p % 4 = 3`. For a feasible pair
`α * 9^b + β * 25^d ≤ n`, subtracting the two restricted offsets in the natural numbers gives the intended difference. Then divisibility by `p` is equivalent to
`α * 9^b = n - β * 25^d` in `ZMod p`. The lemma `dvd_residual_iff_bad` is written with that size hypothesis. If the sum exceeds `n`, truncated subtraction returns zero, and a modular equivalence need not hold.

For `α = 1` or `α = 4`, the earlier bridge gives a total forbidden value `f p` for each prime. An empty obstruction can be assigned a harmless extra exclusion, so avoidance implies safety and the converse is not required.

## Translating a window

Suppose the exponent is `b + s`, where `b` is the zero-based counting index. At a table row `(p,m)`, take
`g p = m * s + f p - s`, using the actual multiplicative order for `m`. By positivity, `s ≤ m*s + f p`, so adding `s` again is exact. Reducing modulo `m` and cancelling the shift proves that a hit at `b+s` forces `b % m = g p % m`. This is `unshift_class`. The theorem `exists_residual_sieve` combines this translation with exact table coverage, so the conclusion speaks about actual primes in the interval.

For example, if `m = 3`, `s = 2`, and `f p = 0`, the shifted value is `4`, i.e. class `1` modulo `3`. Indeed, `b + 2` is a multiple of three precisely for that class. Direct natural subtraction `0 - 2` would return zero and select the wrong class.

## Result at shift two

The theorem `counted_positive_residuals` uses the additional endpoint bound
`α * 9^(M+1) + β * 25^d < n`. Each index satisfies `b < M`, so `2 ≤ b+2 ≤ M+1`. Monotonicity gives a positive residual at every selected index. The output preserves the same duplicate-free index list and lower bound, and ensures that no prime from the stated progression divides the residual.

This result is conditional on the uniform count. It does not construct the 735 core seeds or the restored indices, count distinct residuals across different columns, handle prime 3 or remove larger inert-prime obstructions. It is not a proof of the registered H2. See the [registered-target audit](registered-target-gap-audit.md).

## Downstream contracts

The [87e9 consumer note](../session-87e9/integration/consumer.md) explains how numeric restoration, core seeds, and ordered-table transport would supply `Counted`. Those joint premises and their verification remain separate. On the output side, a639's [column aggregation](../../../lemmas/SunColumnResidualsA639.lean) (inspected blob `2c642b97fd8bc3b54511372d00d9cdff508f06dd`) defines `residual n α β d b` by exactly the same sequential subtraction and exponent `b+2` as our conclusion. Its `HasColumn` quantifiers preserve the list, `Nodup`, lower bound, index bound, and strict positivity in that order.

To use the interface, instantiate its extra predicate with

```lean
fun r : ℕ => ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ r
```

Then for a fixed `count : SunPrimeOrderApplication062e.Counted M R`, the intended `inputs` argument to `parity_residuals` is

```lean
fun α β d hα _ _ hfit =>
  SunPrimeOrderApplication062e.counted_positive_residuals
    (α := α) (β := β) (d := d) count hα hfit
```

The β and d bounds are used by the column theorem to provide the endpoint inequality, not by the per-column implication once that inequality is supplied. For M ≥ 11, d < 9 and α, β in {1,4}, the arithmetic is 25^d ≤ 25^8 = 152,587,890,625 < 282,429,536,481 = 9^12 ≤ 9^(M+1). Thus α·9^(M+1) + β·25^d ≤ 8·9^(M+1). The separate prime-three column contract requires exactly b+2 ≥ 2 and feasibility; transform the sequential natural subtraction to a single sum using `Nat.sub_sub` when calling it directly.

This is a source-level interface comparison. The 22-name check does not import or certify the external column, core or restoration modules, or this joint application. In particular no new simultaneous-survivor, cross-column count or global norm verdict is asserted.

## Repeated windows

For repeated windows, the [a62e row-supply interface](../session-a62e/repeated-periods/README.md) (module [SunRepeatedPeriodsA62e](../../../lemmas/SunRepeatedPeriodsA62e.lean), inspected blob `49451bf928f983fbb6e5105267e46049ac5a09b5`) uses arbitrary natural shifts and arbitrary columns. Its premise is an implication from feasibility at each index. This is why `exists_residual_sieve` takes an arbitrary shift and the size hypothesis comes **after** the choice of one forbidden family. Instantiating `Counted` at that family retains the exact list, cardinality and bound while providing the required conditional safety. The linked a62e handoff gives the candidate term. This interface comparison does not independently verify the joint import closure or discharge `Counted`.
