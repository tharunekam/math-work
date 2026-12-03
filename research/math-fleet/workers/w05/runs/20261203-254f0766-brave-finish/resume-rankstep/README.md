# Single-step ray formalization

`RankStep.lean` is a candidate standalone auxiliary proof. Its prefix is the
byte-identical, previously checked `PredecessorCeiling.lean`; its new suffix
formalizes `rank_step_ray` from the companion paper argument. The new suffix
has not yet received a successful kernel receipt. Do not infer its checked
status from the checked prefix.

The exact source hash and requested theorem are recorded in the run's
`HOSTED_CHECK_REQUEST.json`. The isolated w05 GitHub workflow pins Lean 4.33.1,
Formal Conjectures, and Mathlib to the same revisions as the earlier local
check. It checks source hashes and records compiler output and theorem axioms.
A failure or an unavailable runner is not acceptance.

The original MO 489584 statement remains unresolved. This file is not an
`OMA.solution` submission and no upstream root PR or merge is claimed.
