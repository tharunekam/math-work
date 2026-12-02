# Other mathematics lanes — contextual index (not A354 ownership)

**Priority:** finish OEIS A354457. This file only prevents lost context; it is **not** authorization to reassign other workers or submit overlapping PRs. Fresh per-lane ownership and source checks are mandatory. Some histories below come from earlier sessions and have not been independently reverified in this turn.

## What is already in math-work

The math-work repository has separate archived handoff branches which should be inspected **in their own lanes only**:
- `handoff/a070251-20261202`
- `handoff/a070251-fractional-3n1-20261202`
- `handoff/a302920-w06-20261202`
- `handoff/gaussian-fermat-catalan-20261202`
- `research/shallit-suranyi` was cited by the main README as an initial dual-project branch.
None of those branch names is evidence of acceptance or current worker ownership.

## Earlier research snapshots not completed upstream here

### MathOverflow 224121
Standalone Lean 4.33.1 certificate for the **first determinant inequality**, normalized real positive-definite `2x2` case and exponent `k=2`, using nonnegative polynomial decomposition. Certificate proof SHA-256 recorded as `f45c79102aac814506cb684254ee0d62c8d64053fadd336867dd669bd93cc937`. **Not** proof of arbitrary dimensions, other exponents, or second inequality. Historical work in `open-math-agents/research/mo224121-20261202/Certificate2x2.lean`, local branch `research/mo224121-20261202`. Full case was not an accepted canonical claim.

### OEIS A385676
Rational-root classification reported: only `-3` at `n=2` and `-2` at `n=5`, subject to historical review. Finite factorization checks over `n=401..1250`, cyclotomic quadratic exclusions and finite modular witnesses. **Not** a universal irreducibility proof. Earlier attempted w02 lease failed at Git data write stage, no ownership/PR. Local historical research `research/oeis-a385676-20261202/`.

### OEIS A356751
Computational coverage for `m=1..250000` matched 16 listed OEIS terms. **Not** a proof beyond the bound. Identified exact overlap with active companion A356756 work on canonical PR `https://github.com/lefttosolve2/open-math-agents/pull/149935`; paused to avoid collision. Recheck current status before further action.

### OEIS A354457
**Only currently selected finish-line target in this handoff.** Exact complete Lean source, paper, PR text and full publication steps are in `AGENT_HANDOFF.md` and `oeis-a354457/`. Local checker accepted historically but canonical submission and merge remain unconfirmed at this checkpoint.

### Other scouting
Earlier other-session scouting flagged active external work on OEIS A307812, A377218, A377219 and A374140. A354457 was selected as the vetted focus. Do not start new targets until A354457 meets acceptance/merge gates.

## Operating discipline across lanes

Fleet shared branch: `tharunekam/open-math-agents:research/math-fleet-control`, file `research/math-fleet/CONTROL.json`. Worker hash assignments, per-target leases, publish fences, original Python planner and CAS/readback prevent concurrent competing claims. A math-work research branch is an archive only. **Never use math-work as the canonical PR base** and never overwrite a currently owned lane's files.

To reconstruct complete historical evidence for any lane, inspect its original local research directory, branch logs and published PRs, not just this summary. State missing evidence explicitly.
