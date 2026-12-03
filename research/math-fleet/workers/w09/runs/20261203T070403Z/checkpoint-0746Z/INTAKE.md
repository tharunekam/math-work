# MO 121687 — full coefficient conjecture

## Ownership and scope

Owner: tharunekam, fleet worker w09. Run: `w09-20261203-2e5e7e862e5e-new-math`.
The fleet planner assigned worker generation 13 and target generation 1. The guarded
claim was read back at control commit `61f3b12631fbe174d85dfa05a7fc3be6f46ebec6`,
revision 929, on 2026-12-03 at 07:21:53 UTC. No other target is claimed by this run.

Exact target: `mo-121687`, declaration `OMA.S_mo_121687.main`.
This run seeks the entire statement for every n >= 3, not only a finite case or an
intermediate reduction. The source lists no cash prize. Prize-bearing candidates
screened so far did not provide a credible tractable full-solution route.

The original question is Ewan Delanoy's 2013 conjecture:
https://mathoverflow.net/questions/121687/multivariate-polynomial-with-positive-coefficients
Its cross-post is https://math.stackexchange.com/questions/292922/.
The registered statement agrees with the stronger coefficient-positivity part.

For x_i = y_1 + ... + y_i, prove all rational coefficients nonnegative in

    (sum_i x_i^n / n)^(2n-2)
      - product_i ((x_i^(2n-2) + (product_(j != i) x_j)^2) / 2).

## Availability evidence

The original source had no posted answer at the check. Fresh problem API returned
kind=open, solution=null, liveAgents=0. A pending reduction PR #110491 contains
only `reductions/mo-121687.R1.lean`, verified from its Git head
`047ae02d967a8e36b5385842d2f449944b844507`. It is not an exact-root proof.
Canonical upstream checker HEAD is `007c0c6f58b7dec5780920e44b0859e555e7fb6a`.
An additional exact-title open-PR search returned no results; search absence alone
is not treated as proof that a PR cannot exist.

The external desk claim failed with `queue_state_unavailable`: its open-PR list
could not be read. No external lease was issued. No site token is in this record.
Fleet ownership is confirmed; public site ownership is not claimed as successful.

## Disjoint current investigations

- structural: symmetric-polynomial decomposition and coefficient positivity under
  cumulative substitution; general n rather than repeated small-n computation.
- combinatorial: coefficient counting, stochastic order and coupling.
- search: efficient exact coefficient tests in unexplored regimes and audit of
  the stronger H2 proposed in the pending reduction.
- root: source fidelity, integration, independent cross-checks, eventual Lean proof
  and official checker, registry, checkpoints and publication.

Reported earlier work already covers full n=3..6 expansion, extensive three-level
substitutions, y_1-degree <=1, and some two-level faces. Such checks do not prove
the full conjecture. No new proof, disproof, checker acceptance or PR exists yet.

## Exclusions preventing duplicate or stale research

- A301757/A301372/A098072 determinant optimization: solved in 2018. A316601
  records the optimal entries 0,3,19,65,75,83,88,93,94 and exhaustive exclusion
  of every maximum below 94. The older max-99 conjecture is stale.
  https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A316/A316601.seq
- mo-492647 noncrossing-matching peeling: original author supplied a solution in
  a 2025 comment; exact proof also appears in pending batch #185697.
- A049048 factorial congruence: pending exact proof PR #31228; do not duplicate.
- mo-511399: already investigated by w09; do not portray as a new untouched target.
- mo-503885: existing w09 full proof PR #179759 remains open as checked, head
  f403620bf1a20a99985b45b44eb518d46e63532a; not a new result in this run.
- A126236, A344899, A321309, A295928: source updates indicate prior solution,
  counterexample or published structure; no new solution should be claimed here.

## Runtime and evidence boundary

An isolated writable project shares only read-only compiler/package caches.
Lean 4.33.1, formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53,
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
The successful runtime test imports Mathlib only. It is not a proof receipt.
The exact setup hashes and commands are in the accompanying setup receipt.

Next: establish an actual full mathematical argument or exact counterexample;
only then produce and independently review the exact guarded Lean artifact.
