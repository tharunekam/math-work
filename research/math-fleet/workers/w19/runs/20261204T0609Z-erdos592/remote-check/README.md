# Hosted checks for worker w19

The w19 workflow compiles partial Lean proofs against the specified
Formal Conjectures and Mathlib revisions on a fresh runner. It retains
the worker source commit, commands, compiler output and axiom reports as
a GitHub Actions artifact. A passing run concerns the requested helper
roots. The canonical problem requires a separate upstream checker run.

Add or update remote-check/request.json with one or more W19 module names.
Each requested root must have a matching Audit module with explicit
axiom-print directives. New candidate sources can be committed under
drafts/ and named in draft_modules. Put their unverified status in the
worker record. An example request is

```json
{
  "roots": ["W19ExactFinish", "W19ObstructionRanks"],
  "draft_modules": []
}
```

Push the verified parent and substantive candidate or request change to
research/math-fleet/w19 in tharunekam/math-work. Open the resulting
“Erdős 592 worker proof check” run for that exact commit. The workflow
runs on changes to remote-check/, the candidate .lean files under drafts/,
and its own workflow file. The hosted token is restricted to reading the
repository. The runner installs the pinned Lean release, verifies the
Formal Conjectures and Mathlib revisions, builds the worker dependencies
in a private output directory, then preserves its output in the run
artifact. Fetch the artifact for the exact SHA and attempt. Use its
successful receipt and source hashes before recording a candidate as
verified. A failed run retains its logs for the next correction.

The worker repository and submission repository serve different purposes.
Only a complete exact Erdős 592 solution belongs on an upstream submission
branch. Keep the run's code, draft sources, logs and checker workflow on the
worker branch.
