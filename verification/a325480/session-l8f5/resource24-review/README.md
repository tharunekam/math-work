# Separately pinned full seed25 resource24 artifact auditor

Session `sess-20261211-2248-l8f5`; owner `pr_audit`. This new verifier preserves the old `audit_artifact.py` and shared `followon/evidence.py` unchanged. It does not execute Lean or grant official upstream acceptance.

The frozen driver and workflow hashes are embedded in the new auditor. `launch-template.json` has intentionally unfilled commit/run values and cannot pass the auditor. Fill a separate launch file only after the exact branch commit and hosted run are observed. The input request and original seed manifest remain pinned to their original bytes.

Acceptance requires a successful exact GitHub job, independent artifact/run/head/digest/size binding, all61 dependency/source/audit receipts,23 original groups,71 offsets,7784 nodes, original seed assembly, and47 exact typed declarations with only the standard recursive axioms. Native objects and every sidecar are independently hashed from the ZIP; all local imported object identities must match. The actual source and native object inventories may contain no extra modules.

The sole old-memory exception is the exact fourteen modules in the v2 certificate. Their original `-M12000` native record bytes, source/runtime/object identities, original successful command/log records, original third-run failure, and the complete earlier thirteen-module failure lineage remain bound. Fresh modules cannot be reused. All47 new modules require `-M24000`, strict synchronous compilation, independent kernel replay, and separate hash-bound GNU time resource reports. Every fresh invocation must use `timeout --kill-after=30s 1800s`. All94 new resource streams must exist and report success.

The fresh workflow uses one full-seed pass, so there is no current pilot audit to promote or overwrite. Historical failure summaries are filtered by exact current launch commit and run, retaining failure if it is the current run.

## Invocation after actual completion

```sh
python3 /workspace/scratch/a74350aa6dc4/a325-full24-review/audit_fullseed25.py ARTIFACT.zip \
  --request /workspace/scratch/a74350aa6dc4/a325-notation-fix/pilot/request.json \
  --seed-manifest /workspace/scratch/a74350aa6dc4/a325-inputs/adaptive-seed-25.json \
  --launch launch-ACTUAL-RUN.json \
  --artifact-metadata github-artifacts.json \
  --jobs-metadata github-jobs.json \
  --workflow-source /workspace/scratch/a74350aa6dc4/a325-full24/workflow.yml \
  --report fullseed-audit.json
```

The two metadata files are separately retrieved connector `structuredContent` objects with `artifacts` and `jobs` arrays. They are not read from the ZIP. The workflow source is independently retrieved/frozen at the launch commit. An additional `--artifact-sha256` digest is optional because the independently fetched artifact metadata already supplies the digest; if provided it must agree. Extracted-directory review can only return internal-consistency status (exit2), never authenticated acceptance.

Python AST and CLI-help checks passed before launch. No fullseed artifact or Lean success has yet been claimed by this auditor. Registered H2 still additionally requires the other nine seeds and exact ten-seed helper.
