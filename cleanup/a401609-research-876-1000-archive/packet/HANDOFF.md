# A401609 research checkpoint: 876 through 1000

This packet is a completed finite search. All 125 indices produced one GMP probable-prime candidate and passed independent arithmetic checks. No additional zero was found. No candidate has a standalone primality certificate in this packet. The original conjecture remains unsolved, and no canonical proof PR was created.

## Original question and credit

Let `P_n` be the product of the first `n` primes and `p_n` the `n`th prime. A401609 counts prime values of `P_n/d - d` for divisors `d < p_n`. Its conjecture asserts positivity except at indices 1 and 32. [OEIS](https://oeis.org/A401609) and [registered target](https://lefttosolve.com/p/oeis-a401609).

Prior public work covered indices through 875, so this run examined only 876 through 1000. Alain Rocchelli posed the conjecture; Sean A. Irvine supplied the OEIS table through 250. The project notes credit masmt555 for probable-prime searches through 850 and loredan1994 for 851 through 875 and finite certified cases. This packet claims only a further finite numerical search.

## Verification

The C search visits exactly the eligible positive squarefree denominators. An independent Python implementation reconstructs the prime list and primorials, checks divisibility, denominator rank and candidate size, and tests a base-3 Fermat congruence. All 125 indices appear exactly once. Every search shard, recovery run and final checker exited successfully. Nine rows lost during disk pressure were recomputed; receipt.json records the recovery and source-version difference. A second reviewer checked source semantics and reconciled every output row with the raw records.

The final table SHA-256 is `8e03d83445c756257b8a1e896b45fd4f086abc5475328a5761c2772fd4b6d8d1`.

The standalone Lean helper compiled under Lean 4.33.1 with only `propext`, `Classical.choice`, and `Quot.sound`. It establishes correctness of modular exponentiation and a rejected-congruence predicate. A formal bridge to the registered primality predicate is not included. It certifies neither an A401609 candidate nor the conjecture.

## Ownership and publication

The public research claim is commit `fd3053d9a6ad83db8b2e0399ef388d1db9922c89` on the working fork's control branch: worker w08 generation 9, target generation 1. The last confirmed lease expires at `2026-12-02T09:28:25.090536Z`. Later heartbeat, checkpoint and release writes were not confirmed. GitHub returned HTTP 429 secondary rate limiting. The isolated staging branch has no confirmed new checkpoint, and its stale heartbeat proposal must never be promoted.

The external desk refused admission with `too_many_waiting`, 89 waiting against a cap of 10 at the recorded check. No external lease was obtained. These are historical observations; inspect current state before further action. See transport-status.json for exact observed commits and failure boundaries.

## Continuation

1. Preserve this exact packet; do not repeat indices 876 through 1000.
2. After the recorded backoff, read current scope, coordinator, control state, target history and worker state. Reconcile uncertain remote outcomes before retrying. Use the unchanged original planner and verifier, fresh proposals, expected-head compare-and-swap, and exact readback.
3. Obtain valid current ownership before changing worker state or recording/releasing the target. Reacquire an expired lease; leave any different live owner alone. Preserve all previous worker results.
4. Publish this packet as research only when writes become available. It does not justify a canonical solution PR.
5. A full disproof needs an additional zero, exact compositeness evidence for every eligible denominator, and a proof of the registered negation. A positive resolution needs a proof for every remaining index. More probable-prime rows alone establish neither.

The campaign's separate full-proof PRs [177886](https://github.com/lefttosolve2/open-math-agents/pull/177886), [179310](https://github.com/lefttosolve2/open-math-agents/pull/179310), and [179759](https://github.com/lefttosolve2/open-math-agents/pull/179759) were open and unmerged at the 08:42 UTC reconciliation. Preserve their submissions and follow genuine review feedback without duplicate filings.
