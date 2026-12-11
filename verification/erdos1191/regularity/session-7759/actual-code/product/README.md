# Actual endpoint product band — session 7759

Status: candidate only; awaiting genuine-import hosted verification.

The sole new source is `lemmas/EndpointProductBand7759.lean`. It imports the unchanged original `EndpointScale` module. The inventory pins its bytes and all three original modules. No original source is edited or replaced.

## Exact mathematical argument

A positive actual value has some label `d` in `1..N` with `0 < b d ≤ N`: otherwise every square-root term is zero, including zero denominators. At `N = 4^(j-1)`, the two distinct actual marks `b d` and `b d + d` lie below `2N ≤ 4^j`. Hence the actual count at `j` is at least two. The assumed positive lower value bound supplies this positivity; no independent count or positivity premise is added.

For the lower product estimate, the original previous-scale `code_bounds` gives `value_prev ≤ count_j * aggregate_prev`. The original `step` gives `2 * aggregate_prev ≤ aggregate_j`. Multiplying the assumed lower estimate by four yields `4^j ≤ 2*m*count_j*aggregate_j`.

For the upper product estimate, `count_j ≥ 2` implies `count_j ≤ 2*(count_j-1)`. The original current-scale `code_bounds` and the assumed upper value estimate then yield `count_j*aggregate_j ≤ 2*4*value_j ≤ 8*M*4^j`.

## Required verification

Use the exact pinned Lean 4.33.1 and Mathlib environment prepared by the parent session. Compile all three genuine original modules and then this source. Run `CandidateAxioms7759.lean` for all three new named declarations and require only the standard allowed axioms. Independently replay the new module with the exact `leanchecker`, with the runtime bin directory on `PATH`. Preserve raw command streams and exit codes. No local compile, kernel, or axiom result is claimed by this candidate packet.
