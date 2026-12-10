# Two ways to avoid repeated large-integer row checks

Arithmetic-owner handoff only. Source reviewed: a62e's `SunDigitArithmeticDataA62e` blob `09101aa13e5d37848fab19cbea9d0891da3985f8`, using a639's original schedule `31e34dbb582fbcb5bdc3c6e7d263b9905ffbdc1f`. The two reductions below are mathematical arguments and independent integer checks, not additional Lean acceptances. The semantics and existing owner files are unchanged.

## Reverse induction requires only the charged rows

Use the existing `Eligible N r ss` as the conclusion. At the terminal step, establish the current period equals 2027025 and the remaining rows equal `coreRows`, then use `core_moduli_divide`. The level-product identity by itself does not identify the current period. At a step with radix q and smaller period M = N/q, check M > 0 and N = qM and assume the tail has already supplied eligibility on the remaining rows. It follows that each retained modulus m exceeds one and divides M: these are the first two components of the tail's row guard, or its terminal conditions if the tail is empty. Thus m also divides N = qM and its full uncharged guard follows automatically.

For a charged occurrence, check only that m = qd, d > 0, d divides M and gcd(q, M/d) = 1. Then 1 < m and m divides N follow from 1 < q and M being a multiple of d. The charged guard follows using d = m/q. The filter partition handles every occurrence without needing a row ordering theorem. Use the original checkPeeling head components for q, the exponent, charged count and strict budget; check the period recurrence and positivity once per stage.

Consequently the large-integer row tests can be concentrated on just 527 charged occurrences plus 48 terminal ones. This direction does not even require a separate primality proof for the radices. Membership in a long list is unnecessary if the checks use the actual filtered charged list. A pointwise implication for an arbitrary retained row can directly use the tail certificate; do not expand all tail guards for every parent.

## Forward invariant alternative

Start with `all_table_moduli_divide`. For a stage with q prime, e > 0 from the peeling step, N = q^e L and gcd(q,L) = 1, let m divide N and write N = mk. If q^e divides m, cancellation gives k dividing L. Hence gcd(q,k) = 1; with d = m/q, the smaller period is dk. If q^e does not divide m then q must divide k: otherwise q^e and k are coprime, and q^e dividing mk would force q^e to divide m. This proves m divides N/q and maintains the invariant exactly on the retained list. The period and coprimality checks depend only on the stage, not on the 97,757 individual active-row visits.

## Exact numerical cross-check

[Block and endpoint observations](guard-counts.json) record the original 29 chunks and 28 intermediate ordered lists and periods. The full stage count is 231, with 228 distinct radices. Trial division proved each encountered radix prime as an integer check. Every forward stage had the stated q-adic exponent and coprime cofactor. An independent reverse scan started at 2027025, checked all 48 core rows, checked all 527 charged occurrences against the current smaller period and recovered the exact original 643-digit period. These counts describe different verification strategies; they are not measured runtime improvements.

Original sieve: 91c7b2. Arithmetic source and future edits remain with a62e. Handoff: sess-20261210-010820-87e9.

To reproduce, use checkout 3c6a4b839a061b42eadbd9d8b06ed2bd7340ac0c for the two pinned input files, then run the [guard-check.mjs](guard-check.mjs) script from the repository root with Node. Both Git blob identities are checked before reading any declarations. Its JSON output matched the saved observation byte for byte under Node 24.22.3.
