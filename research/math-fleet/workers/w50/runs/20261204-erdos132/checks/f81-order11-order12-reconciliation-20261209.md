# F81 order-11 / order-12 reconciliation audit (2026-12-09)

This is an evidence-branch audit only. It does not change the W50 claim, any child scope, publisher reservation, or upstream submission.

## Live ownership snapshot

- W50 foreground state: `research/math-fleet/workers/w50/STATE.json` on `research/math-fleet/w50`, blob `ffa60ccde1e8158b36e4bc1ba7d11d5d319f821e`.
- State updated `2026-12-09T14:30:00Z`; generation 3 is ACTIVE; worker lease expires `2026-12-09T15:28:57Z`, checkpoint/control commit `da4304e9d604251e1210b91bd2d74b88f726d15e`.
- Root first finite conjunct remains open. No root publication was attempted.
- W9061637 / W9061638 cleanup scopes and the separate W116 publisher scope remain outside this worker's authority.
- The compact C11 recovery automation is finished with a failed recorded attempt; its expected complete archive and receipt were absent at the evidence head inspected. The earlier native C11 run recorded 109 cases / 24,724 nodes but only 90 cases had a durable checkpoint. Do not label the archive complete.

## Mathematical evidence retained

The F81 work is conditional on the integral split-chart / injective normalized residue-palette hypotheses. It does not establish existence of a suitable valuation for every real configuration and does not prove the unrestricted Erdős 132 finite conjunct.

- `f81_subfield_cap_mod9.md`: unramified split (F_{81}) / (F_9^*) cap-family target-17 exclusion by exact mod-9 lifting computation.
- `f81_subfield_cap_odd_ramification.md`: rigid inconsistent-prefix lemma extends that cap exclusion to arbitrary odd ramification under the stated unit-reference and split-chart assumptions.
- `f81_cap12_and_order13_bound.md`: later all-ramification cap search records cap order at most 11, rational-plane order at most 9, and a remaining triangle-bearing boundary requiring a separate argument.
- `f81_order12_triangle_second_order.md`: records exclusion of 96 rank-deficient order-12 triangle prefixes by second-order equations, for every ramification index, and states a conditional triangle-bearing bound of 11.
- `f81_order11_triangle_replay.md`: a later reverse-pivot replay says all order-11 triangle-bearing prefixes are excluded (1,008 nullity-one leaves; both second-order tests have zero survivors), and explicitly infers a triangle-bearing bound of 10. It says the cap branch remains bounded by 11, so the combined conditional bound is 11.
- `f81_triangle_rank_all_ramification.md`: records an all-ramification full-rank exclusion for line-bearing order-13 subsets, but is superseded in the triangle boundary by the later order-11 replay if that replay's assumptions and coverage are indeed identical.
- `f81_golden_real_extension.md`: separate exact real-algebraic certificate showing neither of two specific golden 11-site metrics admits a one-point extension within an eight-distance palette. This is not a general 11-site classification.

## Required reconciliation before promoting a combined bound

There is a proof-accounting discrepancy that must not be silently papered over:

1. The order-12 second-order note says the triangle-bearing norm-plane branch has maximum order 11.
2. The order-11 reverse-pivot note says every triangle-bearing order-11 set is excluded, which would imply maximum order 10 by hereditary restriction.
3. The notes have different parent commits, traversal implementations, and described terminal populations (96 order-12 leaves versus 1,008 order-11 leaves). The order-11 note says its search tracks only active residue-color columns, but this alone does not prove its hypotheses, candidate universe, and second-order equations cover every restriction arising from the order-12 family.

Before claiming the stronger bound, compare the exact source commits, normalized anchor conventions, active-color masks, candidate domains, rank predicates, and second-order equations. Then replay every order-11 terminal and prove the hereditary restriction map from each order-12 candidate to an order-11 candidate preserves all hypotheses. If that audit fails, retain the conservative order-12 bound. No new theorem is asserted by this reconciliation record.

## Operational limitation

The available connected GitHub reader exposed the W50 worker state and evidence branch, but not the independent central operations registry or a standalone fleet protocol guide in the inspected repository trees. The durable-publisher documentation was read; it is not a substitute for the live central registry. No claim transfer, publisher enrollment, reservation, upstream PR, or merge was attempted.
