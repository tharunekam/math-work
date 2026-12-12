# Original seed 25: focused 24 GB replay

Session `sess-20261211-2248-l8f5`. This packet changes execution resources and the explicitly authenticated reuse boundary. It does not change any Lean source or expected theorem type.

Deploy `resource24/replay.py` under `verification/a325480/session-l8f5/resource24/` and `workflow.yml` as `.github/workflows/a325480-seed25-resource24-l8f5.yml`. The workflow's explicit job name is `seed25-resource24`; its artifact name is `a325480-seed25-resource24-l8f5-<run_id>-<run_attempt>`.

## Inputs and reuse boundary

The proof-input request stays at its existing base path with SHA-256 `4f9ba930811c0401241b508cbcca1cb1f9c2c39f1e4ff5bad690410dfea0edaa`. All original seed archives, canonical parents, Data/Result/assembly sources, exact public types, and the already reviewed two-space Lookup notation repair stay unchanged.

The workflow first runs the unchanged `prepare_partial3_reuse.py` authenticator (`d8c39d35...e772`) with the unchanged `partial3-reuse.json` (`5b2a6d29...13a7`). Its pinned origin is failed run 48901493495, attempt 1, artifact 16583983192. The unchanged earlier helper (`b14d4416...a093`) and `followon/evidence.py` (`214576ba...ec80`) remain separately hash-checked. The original failed G00Result is excluded. The earlier notation-failure lineage remains preserved in provenance.

The new driver requires the v2 certificate's exact schema, failed/incomplete flags, origin, retained lineage, helper hashes, request, current checkout, runtime, and fourteen-module inventory. Every old receipt must match both its certificate SHA-256 and the retained original summary; every source, native object, sidecar, import, stage, exit status, and raw log is checked again. Only these fourteen modules may have the exact original `-M12000` compiler argv. Their receipt bytes are never rewritten or relabelled. A missing or changed prefix record fails the run; it cannot silently become a fresh success.

All other modules are freshly checked with `-M24000`, `-j1`, `-DElab.async=false`, and strict warning handling, followed by the matching independent `leanchecker`. No other module may reuse an old receipt. The four unmodified canonical ancestors retain their genuine compiler-only receipts and inherited default diagnostics, exactly as in the original packet. All noncanonical modules require an independent kernel receipt.

## Single complete replay

The only supported invocation is the seed-25 full pass:

```bash
python3 -I verification/a325480/session-l8f5/resource24/replay.py \
  verification/a325480/session-l8f5/request.json \
  --canonical canonical --worker worker --seeds seeds --formal formal \
  --output RESULT_DIRECTORY --all-groups --resume --require-partial3-reuse
```

This produces one final audit, avoiding an overwritten pilot audit. Success requires exactly 61 completed modules: thirteen common dependencies, twenty-three original Data modules, twenty-three original Result modules, the seed assembly, and one final audit. It also requires exactly fourteen reused prefix modules, twenty-three groups, seventy-one offsets, and forty-seven ordered exact type/recursive-axiom claims. Only `propext`, `Classical.choice`, and `Quot.sound` may occur in those final axiom reports. `official_checked` remains false: this is research verification, not a stock OMA verdict or a proof of the entire registered H2.

## Receipts and resources

The summary adds `partial3_reuse_certificate_sha256` and an explicit `resource_policy` describing the authenticated twelve-gigabyte prefix and fresh twenty-four-gigabyte compiler commands. Fresh stage records retain the original `argv`, exit status, combined-output name and digest; they also record `executed_argv`, `cwd`, and a separately hashed `/usr/bin/time -v` resource file. The wrapper grants no mathematical acceptance. Original prefix records remain byte-identical and acquire no invented resource data.

Each fresh compiler or kernel command runs inside `timeout --kill-after=30s 1800s`, within the resource recorder. The summary records both timeout values. A timeout is a failed stage with its raw output, resource report, and receipt retained, allowing artifact upload before the whole job limit is exhausted. This does not alter any historical prefix command.

The workflow restores the genuine pinned Lean 4.33.1 and Mathlib environment, prepares sixteen GiB of swap on the disposable hosted runner, and retains memory/disk setup output. It uploads full sources, native objects and sidecars, complete raw output, prefix lineage, resource records, and failures. Its push trigger covers only the new driver and its own workflow. Receipt, audit, and README updates do not trigger a second proof run.

The former pilot, follow-on gates, old artifact auditor, and shared evidence module are unchanged. A separate auditor must authenticate this new resource policy and actual artifact before any later reuse or acceptance claim. Original mathematical authorship remains with W9061626 and the original contributors; adammcarter's earlier H2 filing retains priority.
