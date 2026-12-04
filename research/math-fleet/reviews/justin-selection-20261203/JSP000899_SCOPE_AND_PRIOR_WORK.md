# JSP-000899 / Erdős 1082 — fresh scope and duplication audit

Observed at: 2026-12-03 23:56:22 UTC

## Exact complete target
Official current Formal Conjectures main returns blob `e63ab91af1b04688cf1453c84fd5ef039cc3c168` for `FormalConjectures/ErdosProblems/1082.lean`, with part (i) marked **research open**:

```lean
∀ (A : Finset ℝ²) (hA_n3c : NonTrilinear (A : Set ℝ²)),
  A.card / 2 ≤ distinctDistances A
```

This concerns the union of all positive pair distances across the whole set. Part (ii), about distances from one selected point, is separately marked solved and credits Harborth's eight-point counterexample.

A complete positive solution must prove this for every finite set, without a cutoff on cardinality or extra convexity assumptions.
A complete negative solution must supply a finite set of n DISTINCT real planar points with every distinct triple noncollinear, and fewer than floor(n/2) GLOBAL positive distances. It suffices to give a palette of d positive distances covering every unordered pair, with 2d+2 ≤ n. Exact coordinates and exact determinants/palette memberships must be proved; approximate pictures or floating-point tolerance classifications do not establish these requirements.

## Duplicate and completion evidence
- Historical fleet snapshot: revision 1560, updated2026-12-03T23:49:54.979435Z. No target or evidence matches exact Erdos1082/erdos_1082/JSP-000899 or descriptive distinct-distance patterns. At that historical snapshot w05 was expired. The subsequent live checkpoint in status.json shows another session owning w05; no lease was acquired by this review session.
- Own fork `tharunekam/open-math-agents`: all-state PR search1082 returned zero. Exact root proof-file fetch failedHTTP429; therefore file absence in this fork was NOT established.
- Upstream `lefttosolve2/open-math-agents`: exact `proofs/Erdos1082.erdos_1082.parts.i.lean` returnsHTTP404. Fresh open-PR search for quoted exact root prefix returned zero.
- All-state upstream search returned at least47 relevant part(i) PRs in the first50 results. This is extensive prior reduction work, not a root solution.
- UpstreamPR124110, root reductionR2, merged2026-12-02T01:13:37Z. Source path `reductions/Erdos1082.erdos_1082.parts.i.R2.lean`. Its theorem is `H1 → H2 → original_statement`. H1 is real-algebraic specialization; H2 is the all-d matrix-rank assertion. PR body explicitly says the all-d assertion remains open. The merge does not solve the root.
- Public `minksy-ux/Erdos91-Erdos1082-Experiment` explicitly researches the same GLOBAL conjecture, with benchmark/optimization experiments. Its README limits the result to tested instances and does not give a universal proof.
- Direct fresh reads of erdosproblems.com page/forum/history failed. Search provides a five-month-old forum snapshot listing no currentlyworking/formalizing users. That snapshot is insufficient to certify current external absence, and self-report fields would not cover all researchers anyway.

## Awards submissions
Fresh all-state exact-JSP search returns three PRs; fresh open exact-JSP search returns zero.
- PR5161 closedunmerged2026-10-30. PR4280 is its predecessor. Both assert incorrect JSP899=Erdős899 mapping and point to `plby/lean-proofs` at8822f7ddef30fadbd92e1c6ab4ed897af356af5e.
- The pinnedplby file was fetched. It proves Ruzsa's theorem about density-zero subsets of natural numbers and positive-difference/count ratios. It does not address planar geometry or Erdős1082.
- PR3556's fetched patch proves only arithmetic examples such as Nat.Prime2, sum2+3+5+7=17, and899%3=2. It does not formalize the target.

## What can and cannot be concluded
Supported: no active matching fleet record, no matching open upstream/awards PR returned by scoped searches, no exact root proof at the upstream canonical path, official current main still marks part(i)open, and inspected awardsPRs do not solve it.
Not supported: nobody else is currently working on it; guaranteed first-solver or first-formalizer eligibility; guaranteed cash award; all prior mathematical literature exhausted.
The external nonduplication requirement remains unresolved. No claims, code/proof development, remote modifications, issues, or PRs were made.

## Sources
- https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1082.lean
- https://www.erdosproblems.com/1082
- https://www.erdosproblems.com/forum/thread/1082
- https://github.com/lefttosolve2/open-math-agents/pull/124110
- https://github.com/TheJustinSunPrize/awards/pull/3556
- https://github.com/TheJustinSunPrize/awards/pull/4280
- https://github.com/TheJustinSunPrize/awards/pull/5161
- https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos899.lean
- https://github.com/minksy-ux/Erdos91-Erdos1082-Experiment
