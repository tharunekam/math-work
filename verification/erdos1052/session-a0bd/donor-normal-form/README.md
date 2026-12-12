# Donor fixed-order normal form

Session: `sess-20261211-2244-a0bd`. Claim commit: `bd2ab0ee253156ca62ee0212fb896d971adc5cbe`.

Status: PROVED. The complete corrected replay passed strict compilation, exact imported types and the named standard-axiom audit. The existing divisor, uniqueness and multiplicity lemmas remain separately proved with their original archived receipts.

Accepted source `0f40bd6e6a2b0c15372dfcf0f4400fad63e43acc` passed
[run 48903986155](https://github.com/tharunekam/math-work/actions/runs/48903986155),
job `150401993736`. All eight modules compiled with empty diagnostics; the
ninth command checked fourteen independent expected types and fifteen named
axiom sets, each containing only `propext`, `Classical.choice`, and `Quot.sound`.
The original artifact `16584992788` is 25,116 bytes with SHA256
`a6d48fe47ac7300a937c64706eba11437562874dee3d72ed721b44fd352e6e3d`.
The complete artifact, metadata, logs, frozen controls and independent reviewer
are retained under `successful-run/`. The independent `final-review.json` has
SHA256 `704ad770d948cfd61ae254416d8fa24405628548afc068dcb47f206345a85626`.

Run [48903246453](https://github.com/tharunekam/math-work/actions/runs/48903246453)
at source `d3b059a8739533f8e7d0259c6c608c6fed64725e` compiled the first seven
modules with zero warnings, including the new order and cofactor lemmas.
The final assembly failed the unchanged warnings-as-errors gate because
`push_neg` is deprecated in the pinned Mathlib. The sole proof-source repair
replaces `push_neg at hall` with `push Not at hall`, exactly as the compiler
diagnostic requests. The theorem signature and independent expected-type
audit are unchanged. The original 20,628-byte artifact, metadata, full logs
and all 32 members are retained under `first-run/`; `repair-review.json`
records the exact byte comparison. That failed result is retained separately
from the accepted corrected replay.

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

The source preflight corrected a nonexistent `Mathlib.Tactic.Omega` import to the actual core `Init.Omega`; no proof statement or term changed. The later tactic-spelling repair likewise changed no theorem statement. Both source and independent type gates have now passed.

This is a necessary-condition classification. It supplies no upper bound on the remaining cofactor or the size of the residual support. The complete registered finiteness theorem, even exponents, and the `q=3` case remain open. This support packet is not an upstream submission.
