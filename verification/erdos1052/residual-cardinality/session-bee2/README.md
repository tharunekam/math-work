# Full-range six-prime replay repair

The independent 154-module replay failed in run 48233490972 while elaborating `ResidualSix41B8x4d7f`. The preceding 32 modules passed the original runner. The failed aggregation uses seven nested slice-join applications with implicit interval sizes. The compiler reached its default recursion depth.

A local reproduction obtained the same diagnostic. Increasing only the recursion limit to 40,000 exposed a deterministic heartbeat timeout. Supplying each interval's start, length, function, and two output lists directly makes the same concatenation proof compile. The repaired declaration passed strict Lean 4.33.1 and a separate `leanchecker` invocation. Its theorem type is identical.

The repair generator applies explicit adjacent-interval joins to the aggregations in the older packet. All local numerical proof declarations are retained. The manifest records each original and derived source digest and the unchanged result type. A complete independent replay of the derived packet is in progress.

The prior session's independently checked uniform proof classifies the same four Euler balances at every admissible exponent. Its successful receipts are recorded under `../session-4d7f/uniform-finset/`. This work repairs the separate exhaustive-enumeration replay; the complete derived replay is still pending.

The portable generator reproduces exactly the 71 corrected source byte strings in `source-repair.json`. The 154-module derived import plan is in `derived-module-plan.json`. All 19 pinned donor modules and all 242 private numerical declarations remain unchanged. The new `e1052-six-slot-repair-bee2.yml` workflow validates the original archive and plan, applies only these hash-bound source changes, and uses the original unmodified verifier for strict compilation, independent kernel replay and the axiom audit. It does not reuse the failed attempt to repair the driver by increasing only a budget.
