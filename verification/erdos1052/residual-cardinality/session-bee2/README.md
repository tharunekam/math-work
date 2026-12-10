# Full-range six-prime replay repair

The independent 154-module replay failed in run 48233490972 while elaborating `ResidualSix41B8x4d7f`. The preceding 32 modules passed the original runner. The failed aggregation uses seven nested slice-join applications with implicit interval sizes. The compiler reached its default recursion depth.

A local reproduction obtained the same diagnostic. Increasing only the recursion limit to 40,000 exposed a deterministic heartbeat timeout. Supplying each interval's start, length, function, and two output lists directly makes the same concatenation proof compile. The repaired declaration passed strict Lean 4.33.1 and a separate `leanchecker` invocation. Its theorem type is identical.

The repair generator applies explicit adjacent-interval joins to the aggregations in the older packet. All local numerical proof declarations are retained. The manifest records each original and derived source digest and the unchanged result type. A complete independent replay of the derived packet is in progress.

The prior session's independently checked uniform proof classifies the same four Euler balances at every admissible exponent. Its successful receipts are recorded under `../session-4d7f/uniform-finset/`. This work completes the separate exhaustive-enumeration replay.
