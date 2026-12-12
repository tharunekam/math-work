# Donor fixed-order normal form

Session: `sess-20261211-2244-a0bd`. Claim commit: `bd2ab0ee253156ca62ee0212fb896d971adc5cbe`.

Status: complete source terms prepared; strict Lean compilation and independent receipt authentication pending. The existing divisor, uniqueness and multiplicity lemmas remain separately proved with their original archived receipts.

## Exact result

Retain the existing balance for an odd exponent `a`, a prime `q ≠ 3`, and an arbitrary finite support `S` of primes:

```lean
(2 ^ a + 1) * (∏ s ∈ S, (1 + s)) = 2 ^ b * q ^ j * (∏ s ∈ S, s)
```

`DonorNormalFormA0bd.odd_exponent_normal_form` proves that either every divisor of `a` is one modulo six, or, with `d = orderOf (2 : ZMod q) / 2`, the following all hold: `d` is prime, `d % 6 = 5`, the order of two is `2*d`, and `a = d*m` for an odd `m` not divisible by `d`, every divisor of which is one modulo six.

`DonorOrderA0bd.order_eq_twice_prime` derives the exact order from `q ∣ 2^p+1` at an odd prime index. It derives `q ≠ 2` rather than assuming it. `DonorCofactorA0bd.cofactor_restriction` removes the exceptional prime once using the proved square exclusion. Any forbidden divisor of the cofactor would be coprime to that prime and force `q ∣ 3` by the earlier common-divisor theorem.

All original balance hypotheses are retained. No fixed support-cardinality bound, finite list of donor primes, or avoidance assumption is introduced. The original 5f75 balance and 6070 prime-factor helper credits are retained through the unchanged earlier modules and source headers.

## Verification and limits

The extended exact request in `../donor/request.json` binds eight modules, fourteen independently stated expected theorem types, and fifteen named axiom reports. The dedicated donor workflow retains its exact Lean 4.33.1 / FC / Mathlib pins, strict warning gates, fresh import audit and standard-only axiom checks. Its receipt does not claim an independent `leanchecker` run or official registered-target verdict.

The source preflight corrected a nonexistent `Mathlib.Tactic.Omega` import to the actual core `Init.Omega`; no proof statement or term changed. Actual Lean acceptance remains the next gate.

This is a necessary-condition classification. It supplies no upper bound on the remaining cofactor or the size of the residual support. The complete registered finiteness theorem, even exponents, and the `q=3` case remain open. This support packet is not an upstream submission.
