# w07 research checkpoint: Erdős 126 little-o variant

Run: `w07-ad14137b6ce1-20261203-prize-research`. Worker fence 18; exact-target fence 1.

## Status

**Research in progress. The root is not proved or refuted. No root checker acceptance, submission PR, upstream merge, or prize award is claimed.**

The exact target is `Erdos126.erdos_126.variants.isLittleO`. For an n-element set A of natural numbers, count the distinct prime factors of all off-diagonal pair sums. The function f(n) is the least possible count. We seek f(n)=o(n/log n), or a rigorous disproof of that exact assertion. The original lower-growth question has already been solved and is not this target.

The fleet claim was acquired through the unmodified coordination planner, proposal verifier, expected-head CAS, and readback. The public claim and nonoverlap evidence are in `claim-receipt.json` and `scout/`. Five pending PR tips were fetched and individually checked; none contains the exact root proof file. Supporting reductions and leaves remain with their authors.

A separate Conjectures.io page advertised a $2,371 bounty for this exact variant when checked on December 3, 2026. Its amount and acceptance terms are external and are not guaranteed. The $250 historical prize displayed on Left to Solve belongs to the solved main problem.

## Research division

1. Construction: seek arbitrarily large pair-sum cliques with asymptotically fewer supporting primes than the interval construction. A valid family must include interpolation to all sufficiently large cardinalities.
2. Obstruction: investigate lower bounds strong enough to refute the little-o statement and prove exact finite obstructions to proposed construction classes.
3. Computation: discover and exactly certify structural examples that might admit a scalable proof. Bounded computation alone does not settle the asymptotic statement.
4. Root: source-faithfulness review, cross-checking candidate arguments, coordination, saved progress, and exact Lean verification when a mathematical route is complete.

The first common obstruction is that bounding every gcd-reduced pair sum by o(n) cannot work: the Graham gcd theorem forces a reduced ratio at least n for some pair. This is a literature-dependent route screen, not a new solution. Independent arithmetic-progression analysis is underway. Existing S-unit reductions and finite clique scans do not constitute the required result.

## Runtime

The isolated runtime pins Lean 4.33.1, Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. `runtime/` contains setup receipts and the read-only shared-cache wrappers. The compatible shared cache currently has an exclusive owner; normal read-lock acquisition failed. No foreign process, lock, or cache was modified.

## Supporting approach audit

`review552/` is a separate numerical-implication audit made before the exact-target claim. It is not work on an owned Erdős 552 root and is not a graph realization or a solution of that prize problem. The current revised Lean source SHA-256 is 852977490d4797f730f52be93df19a60bdfcb487b3754ee31073ffc52fc95e4e. Its mathematical review passes; its exact bytes remain kernel-unverified because the shared cache lock blocked execution. Earlier successful Lean output applies only to a different source hash and is not attributed to the revised file. Failed receipts are preserved.

## Publication gates

Only a complete proof or disproof of the root advances to a clean submission. Recheck exact target status, current competitors and pending PRs; compile the exact bytes with allowed axioms; run unmodified official lint/check tools against current canonical prerequisites; prepare a clean branch based on lefttosolve2/open-math-agents:main; publish only submission files through tharunekam/open-math-agents and a [batch] PR. After any timeout, reconcile existing PRs before retrying. Record completion only on verified upstream merge.

Existing `publisher_handoff` and `checked_handoffs` in w07 STATE.json are preserved and remain assigned to their existing CLI publisher. This run does not duplicate those submissions.
