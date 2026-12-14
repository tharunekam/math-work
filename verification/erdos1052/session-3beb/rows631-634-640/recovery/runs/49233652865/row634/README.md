# Row634 hosted native gate: independently reconciled

**Verdict: PASS_ROW634_NATIVE_GATE_RECONCILED.**

Session: `sess-20261214-0600-3beb`. Reviewer: `/root/swarm_audit`.

This evidence records [run 49233652865, attempt 1, job 151463235575](https://github.com/tharunekam/math-work/actions/runs/49233652865/job/151463235575), whose workflow head is `b18a369b511ca4966e553b6ccbef0c2e1ffe8569`. The job and every listed job step concluded successfully. The verifier checked immutable proof inputs from `cb49e161e705c0b09f3469d4926cce9bd39c7740`.

## What was checked

The complete decoded job log contains 240 ordered `E1052_TEXT` chunks. Strict Base64 and UTF-8 decoding reconstructed **226 files totaling 192,091 bytes**. Every chunk index, count, length and file digest matched. The files in `text/` preserve the recovered bytes exactly; `text-manifest.json` lists their SHA256, Git blob identity and chunk lengths.

All **55 stages** agree across the emitted stage records, final report and individual receipts. Their command arguments, order, source paths, captured stream digests and reservations match the expected pipeline:

- One Lean version check.
- Twenty-seven strict compilations with `-j1 -M3500 -DwarningAsError=true`.
- Twenty-seven independent kernel replays: a fresh replay of `PureNumericDefault` and its core imports, followed by every project module in dependency order and the explicit contract module.

Every stage returned exit code 0, with no timeout, RSS stop or watchdog error. All stderr streams are empty. Ordinary compilation stdout streams are empty. The exact contract stdout contains the three expanded original theorem types and their axiom reports.

The sealed-object manifest has exactly 27 objects: three foundation modules, the row's 23 modules, and its explicit contract module. All **29 input bindings** reproduce the immutable GitHub file bodies, UTF-8 byte counts, SHA256 values and Git blobs. The import graph matches those source files, with no additional project imports.

## Exact theorem contract

The checked original namespace is `E1052H3Ced9.Remaining.Ordinary2833`, for packet row 634, ordinary table index 7 and base 2833. The original certificate literal is retained. Root-qualified, nonimplicit examples type-check `position`, `accepted` and `closed` against the canonical original constants.

| Theorem | Reported axioms |
|---|---|
| `position` | `propext` |
| `accepted` | `propext`, `Classical.choice`, `Quot.sound` |
| `closed` | `propext`, `Classical.choice`, `Quot.sound` |

Universe suffixes in the raw `pp.all` reports were normalized only when comparing axiom names.

## Runtime and resources

The runtime reports Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The native verifier body matches SHA256 `121c9281536142c976b8a83e88fb2d5f170d77fbccbf276a4c07e0f5279bed15`. Its official archive and two executable pins match the finalized request and the complete native result.

| Measure | Observed |
|---|---:|
| Successful stages | 55 |
| Generated object bindings | 27 |
| Sum of stage elapsed times | 127.827 seconds |
| Longest stage | 47.093 seconds |
| Maximum sampled process-tree RSS | 1,703,828 KiB |
| Configured per-process limits | 300 seconds; 3,500 MiB; one thread |

The direct-process and process-tree RSS values come from separate sequential samples; all recorded maxima remain below the configured limit.

## Evidence and limits

`job.log` is the complete decoded GitHub job log. `api-run.json`, `api-job.json` and `api-artifact.json` preserve the retrieved GitHub metadata. `independent-review.json` records all 55 stage checks, 29 immutable input checks, exact pins and generated-object bindings.

The final-result file is **67,224 bytes**, SHA256 `d3863b590176fccaa409c23a1ede2c4861740b006feb77d29d9a301565eae598`.

GitHub reports artifact **16724919616**, size **4,286,741 bytes**, ZIP SHA256 `bbfe4509b15bb1c66f6a2bc68d74255234cdd2bec1c9523280775e5100b469cd`; the upload log agrees. **The artifact ZIP was not independently downloaded or extracted while the local executor was offline.** The complete SDK inventory and generated binary objects are therefore represented by hosted bindings, not locally recomputed binary hashes. This review makes no claim of an additional local Lean run.

The isolated archival commit adds only evidence under this row634 directory. It does not alter proof sources, shared ownership, CI controls or upstream submissions.
