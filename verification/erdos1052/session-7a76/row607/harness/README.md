# Reproducible verification of original E1052 packet row 607

Session: `sess-20261214-0603-7a76`.

`verify.py` checks the unchanged `position`, `accepted`, and `closed`
propositions for original H3 packet row 607, six-hole table index 66,
width 22621. The independent `review.Row607Contract` repeats the original
literal theorem types. A successful run establishes this row only. It does
not establish a complete H3 union, a registered stock-checker verdict,
upstream publication, or a canonical merge.

## Frozen inputs

The source manifest binds all 25 modules and the original target source by
byte length, SHA-256, and Git blob ID. There are 42 requested recursive axiom
reports, including all 19 segment equalities, the initial and cutoff facts,
the residual chain, three original endpoints, three independent type
contracts, and every theorem in the frozen composition and adapter files.

The `source_commit` field identifies the 21 candidate modules at
`c503ad715c581280379e25beb50f8b550babb3c8`. The independent contract was local
review material when this manifest was frozen; it is **not** claimed to be
present in that candidate commit. `source-origins.json` records this boundary
and separates the candidate, dependency, original-target, and contract
bindings. The contract SHA-256 is
`b191c8039f01996853bd85b53fc530da9e1749daf864306f802adc0afdde02f1`.

The genuine Lean release is `leanprover/lean4:v4.33.1`, compiler commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The distribution archive SHA-256 is
`890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`.
The runtime manifest binds every retained executable, shared library,
Init artifact, and symlink. It is checked before and after the proof run.
No Mathlib is needed by this exact proof closure.

## Canonical command

From the session workspace:

```bash
python row607/harness/verify.py \
  --source-root row607 \
  --manifest row607/harness/source-manifest.json \
  --manifest-sha256 b1e98669f948d826abf73d928945f3d8748580e591e58b0c115b1349739fce5b \
  --toolchain lean-minimal \
  --runtime-manifest lean-minimal/runtime-manifest.json \
  --runtime-manifest-sha256 58c5e235efa0908e5a04b8d14a8cbdfc308ad8fb8f4ef733ac08eee0b91be99a \
  --output row607/evidence/run-001 \
  --memory-mib 3500 \
  --compile-seconds 300 \
  --kernel-seconds 300
```

Use a new, nonexistent evidence directory for each attempt. An attempt that
fails is retained as failed, even if a subsequent attempt succeeds.

## Meaning of the checks

The runner copies the exact pinned source bytes into a new project directory.
It never imports the development directory's objects. Each source is built
with `--trust=0 -j1 -DElab.async=false -DwarningAsError=true -M3500`.
The compiler must exit zero and produce empty stdout and stderr for each
ordinary source module. Every module then has a separate
`leanchecker --verbose MODULE` invocation, including dependencies, cursor
data, segment proofs, final assembly, and the independent contract.
This is an all-module native replay; it is not the checker's `--fresh`
transitive mode.

A separately compiled audit module imports the full closure and requests
each named `#print axioms` report. The exact expected report set must appear,
and every reported axiom must be in `{propext, Classical.choice, Quot.sound}`.
The audit module also receives a native replay. Source scans reject explicit
`sorry`, `admit`, custom `axiom`, unsafe/native proof shortcuts, and changes
to strict options. These scans supplement genuine compiler/kernel checks.

Every command records its exact argv, cwd, environment, UTC times, elapsed
time, exit code, raw stdout/stderr, and process-group RSS samples. The runner
enforces a Lean heap cap, a sampled total RSS cap of 3500 MiB, and a 300-second
wall-clock cap per compile or replay. Timeout/resource failures terminate
the command's process group and fail the run. A 30-second cap applies to the
compiler-version query.

`result.json` is marked `passed` only after all commands, all named axiom
reports, all source rechecks, and the final runtime recheck succeed. It also
records generated object sizes and hashes. `commands.json`, full raw logs,
both manifests, the executed runner, the source snapshot, and `SHA256SUMS`
retain the complete verification evidence.
