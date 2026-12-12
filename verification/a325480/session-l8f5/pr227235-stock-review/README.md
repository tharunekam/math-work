# Independent evidence for the earlier A325480 H2 filing

Session: `sess-20261211-2248-l8f5`.

This directory records the genuine current stock check of adammcarter's existing
[PR #227235](https://github.com/lefttosolve2/open-math-agents/pull/227235).
It does not transfer authorship, create a duplicate filing, or perform a merge.

## Observed launch

- Repository: `tharunekam/math-work`.
- Run: `48909269434`, attempt `1`.
- Harness commit: `b0a90f11ecddb5efa104d38fa3f1b9d457638b5c`.
- Workflow: `450560522`, `.github/workflows/a325480-pr227235-stock-l8f5.yml`.
- Job: `150420133342`, `pr227235-stock`.
- Trigger: push to `swarm/problem-oeis-a325480` at `2026-12-12T00:55:31Z`.
- Initial observation: the four exact checkouts and official toolchain installation
  completed successfully; pinned Mathlib restoration was running.
- At `2026-12-12 00:59:56 UTC`, restoration had passed and the genuine stock checker
  step was running. There was no final verdict yet.

`run-initial.json`, `jobs-initial.json`, and subsequent `jobs-observed-*.json` are
actual read-only GitHub API observations. The direct job-detail URL was rejected
by the connector's endpoint policy, so the supported run-jobs API supplies job
identity and step status. No unavailable job fields are inferred.

## Source identity

`source-check.py`, `source-request.json`, and `source-workflow.yml` were independently
retrieved from the actual launch commit. Their exact reviewed hashes and Git blobs
are in `source-readback.json`. They are evidence copies, not modified executables.
The original author proof is SHA256
`f1e5ebcb7e90913d520ebd775c5cfadc2a20799092d3515a4d828a02b92a4e65`;
the original source and all trusted current checker inputs must match the actual
artifact before a success can be authenticated.

## Artifact audit

`audit_stock_artifact.py` is a standalone, read-only audit of the ZIP and separately
saved actual GitHub `run-final.json`, `jobs-final.json`, and `artifact.json`. It
binds the run, head, attempt, job, artifact name, digest and size; then streams every
result member against the complete checksum inventory. It checks the committed
driver/request/workflow identity, all 102 trusted upstream inputs, exact original
proof, runtime/package pins, original checker command and exit, unchanged verdict,
exact registered target, guard and recursive axiom report, and all four original
canonical sources and native objects/sidecars. It preserves only small checker
evidence as extracted files; the ZIP remains the complete original artifact.

Invocation after the final API metadata and ZIP have actually arrived:

```sh
python3 audit_stock_artifact.py ACTUAL_ARTIFACT.zip --metadata .
```

Exit `0` means authenticated stock acceptance. Exit `2` records an authenticated
failed hosted execution with no proof acceptance. Exit `1` means evidence does
not establish acceptance; the exact audit failure remains in `independent-audit.json`.
The audit executes no Lean itself and claims no extra kernel replay. The original
checker deletes its temporary submission and internal stderr and keeps only its
last 6000 inner Lean-log characters in `verdict.json`; complete outer stdout,
stderr, resources and the exact final verdict are retained without modifying it.

Until an actual completed artifact passes the audit, no full H2 proof acceptance
has been established by this independent run.
