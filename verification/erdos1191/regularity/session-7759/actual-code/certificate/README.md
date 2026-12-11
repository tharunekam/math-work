# Exact actual-code regularity certificate

Session `sess-20261211-2243-7759`; owned obligation
`actual_regular_interval_7759`, claimed at
`1e3aa0e89403d9f86679e1182474b77555390c71`.

The complete candidate is `lemmas/EndpointRegularityCertificate7759.lean`.
It imports the genuine `lemmas.EndpointFinsetBridge7759`,
`lemmas.EndpointProductBand7759`, and `DyadicSquareBridge7759` modules.
Original W96, W9061606, 3727, and 6b31 attribution is retained.

## Exact contract

Put `F j = Erdos1191.EndpointScale.count b j`,
`C = Erdos1191.EndpointScale.aggregate b K`, and
`B = DyadicSquareBridge7759.before F K start`. For the original consistent code,
`1 ≤ start ≤ K+1`, and every `start ≤ j ≤ K`, assume only

```text
4^(j-1) ≤ m * Erdos1191.EndpointTriangle.value b (4^(j-1))
Erdos1191.EndpointTriangle.value b (4^j) ≤ M * 4^j.
```

`interval_certificate` concludes

```text
4^K * (K+1-start) ≤ 2*m * (C^2-B^2)
C^2-B^2 ≤ 16*M*4^K * (K+1-start).
```

All operations are over the naturals. No lower-product bound, positive
multiplier, two-mark condition, rational conversion, or asymptotic result is an
additional premise. `EndpointProductBand7759.product_band` supplies the actual
product inequalities and derives the needed mark count internally.
`EndpointFinsetBridge7759.cumulative_eq_aggregate` identifies the terminal
numerator with the original aggregate. The initial square remains the prefix
before `start`; when `start=K+1`, the interval and difference are empty.

The public inventory is exactly:

1. `EndpointRegularityCertificate7759.fraction_free_interval_lower`.
2. `EndpointRegularityCertificate7759.dyadic_interval_certificate`.
3. `EndpointRegularityCertificate7759.interval_certificate`.

The first theorem multiplies the additive square-step inequality by the
denominator before telescoping. Its final natural subtraction is justified by
that additive inequality and `Nat.mul_sub_left_distrib`. The second rescales
each product to the final denominator using
`(2^(K-j))^2 * 4^j = 4^K`; its upper estimate uses the previously proved horizon
bound. The third supplies every product hypothesis from the original means.

## Local verification scope

`std-arithmetic-receipt.json` covers **only the first two proof bodies**.
`verify_std_arithmetic.py` extracts that exact generic section from the complete
candidate, with no theorem or axiom stubs, into `build/StdArithmetic.lean`.
It rebuilds unchanged real `DyadicShellIdentity7759`,
`FiniteSquareTelescoping7759`, and `DyadicSquareBridge7759` dependencies after
checking their published source hashes. Strict synchronous Lean 4.33.1
compilation and a separate stock `leanchecker StdArithmetic` replay both pass.
Both named reports contain only the approved standard axioms. Raw commands,
stdout, stderr, source hashes, and object hashes are retained here.

The full candidate and its actual-code assembly **still require genuine-import
hosted verification**. No local Mathlib build, original registered checker
acceptance, root proof, or H2 solution is claimed by this packet. The root agent
owns the joint hosted check and ledger status.

Reproduce the local arithmetic check from the problem worktree:

```bash
python verification/erdos1191/regularity/session-7759/actual-code/certificate/verify_std_arithmetic.py
```

`diagnostic-01.stdout` records an earlier redundant `rfl` after a rewrite had
already closed its goal. That failed run is not an accepted proof or axiom
audit; its compiler-generated `sorryAx` report belongs to that rejected state.
The redundant tactic was removed. `diagnostic-02.stdout` records the subsequent
successful preliminary compile. The final reproducible receipt and its
`native-*` streams are authoritative for the exact generic section.

Complete candidate: 6,330 bytes, SHA-256
`69c3dd47d2e1a30610e804ede5ec18f1af9b96043156bcd61207d68a27a81316`.
