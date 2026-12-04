# Independent hosted Lean helper job: source review

## Status

This packet is prepared locally. **No Lean compiler, hosted workflow, network request, official checker, or publication action was executed by this preparation.** Python source parsing, Bash syntax checking, YAML parsing, exact-file hashes, local Git object comparisons, and the helper source/theorem inventory checks passed.

The next action is root review, followed by publication of this packet and its workflow to the separate verification branch only when the shared GitHub gate permits. A successful future job would establish the seven helper compilations and their axiom audits. It would not establish the complete A214294 result.

## Exact sources

The first five files were compared byte for byte against local Git objects at `d29d7f9d190fbd19a99c676c38194ee0cb184cfe`, with `GIT_NO_LAZY_FETCH=1`. Their working-tree copies were clean. The hosted job repeats the binding against a pinned checkout before compiling the copied bytes.

| Module | Theorems audited | SHA256 |
|---|---:|---|
| Geometry35 | 23 | `9a16f0da93d20fb2c068d88391e34da84ddad9b6040b1166c40b8cfdb44d915e` |
| Sinz35 | 7 | `e2bad8430e94ca0ff43cb8656fd384008f06f50d5462449e9e219cfd99aa3ba4` |
| Encoding35 | 7 | `8d9eb7354e12068395c51555c70e260463224f36507d3bd782bcdcc6c8df58d8` |
| Rup35 | 8 | `8621b695e471906b808ef2d940787be617c2817d544ffa9b672a2e10adced2f4` |
| CertificateBridge35 | 2 | `456189ae1cb2743bca27fb31b0302cc0e8bfc553ea48d3464f3f13a08b7b044d` |
| Unit446Review | 3 | `48d774771a7da8ae54538ae9701ae6b0f0455a4c956aab7106dbfd3445b8e3d2` |
| Component35Review | 3 | `332d4c30af70bec1c18f8376c62ddf1fc79b20e7ea0917b5ff40ed604a5bee78` |

The exact original source links, Git blob IDs and byte counts are in `source-provenance.json`. All five primary links are pinned to the same immutable source commit:

- [Geometry35](https://raw.githubusercontent.com/tharunekam/math-work/d29d7f9d190fbd19a99c676c38194ee0cb184cfe/research/math-fleet/workers/w10/runs/20261203T1455Z-new-math/packing35/lean-audit/derived/Geometry35.lean)
- [Sinz35](https://raw.githubusercontent.com/tharunekam/math-work/d29d7f9d190fbd19a99c676c38194ee0cb184cfe/research/math-fleet/workers/w10/runs/20261203T1455Z-new-math/packing35/lean-audit/derived/Sinz35.lean)
- [Encoding35](https://raw.githubusercontent.com/tharunekam/math-work/d29d7f9d190fbd19a99c676c38194ee0cb184cfe/research/math-fleet/workers/w10/runs/20261203T1455Z-new-math/packing35/lean-audit/derived/Encoding35.lean)
- [Rup35](https://raw.githubusercontent.com/tharunekam/math-work/d29d7f9d190fbd19a99c676c38194ee0cb184cfe/research/math-fleet/workers/w10/runs/20261203T1455Z-new-math/packing35/lean-audit/derived/Rup35.lean)
- [CertificateBridge35](https://raw.githubusercontent.com/tharunekam/math-work/d29d7f9d190fbd19a99c676c38194ee0cb184cfe/research/math-fleet/workers/w10/runs/20261203T1455Z-new-math/packing35/lean-audit/derived/CertificateBridge35.lean)

The new sources were copied unchanged from root's review files. `Unit446Review.lean` is 122,207 bytes; `Component35Review.lean` is 2,684 bytes. No source edit was made to ease compilation.

## Runtime and statement binding

The runtime setup follows the saved successful W09 official job log, [run 47234258189](https://github.com/tharunekam/math-work/actions/runs/47234258189), whose workflow was at `d8f81c5124cccdac3a86e97250cb9a4eaec3e429`. A local excerpt and the full log's SHA256 are preserved. This is provenance for runtime setup, not evidence that the new helper files compile.

| Input | Pin |
|---|---|
| Lean release | `leanprover/lean4:v4.33.1` |
| Lean commit | `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| Linux release archive SHA256 | `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235` |
| Formal Conjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Lake manifest SHA256 | `c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9` |
| Planned canonical checker reference | `45583739b5a48476aafa12295eb4ffdca4394523` |
| Canonical tools tree | `bd31ae738464861deea081256c62177c3d90223c` |
| Canonical data tree | `aec07a153dc3cad64bddac60b64af57a3fb79aff` |
| A214294 statement Git blob | `8e6f47db25dce111b34a67c5e5c0c7e474202d37` |
| A214294 statement SHA256 | `25bfbaabd622fca54b35b71a17311b81a8c59ce21db9e8dc1223b03ecd8c99f5` |

The statement blob was independently read from the local canonical tree at `9992fa76063be6acf2ee77cab39b362f7ec1d787`; its saved bytes match the prior successful helper artifact. The planned checker reference `45583739...` is a known fixed reference from the saved official job log. It is not claimed to be current live main. Its A214294 statement binding must pass in the future hosted job before compilation can proceed.

The canonical checker files `check.sh`, `lint.py`, `oma_stage.lean` and `oma_audit.lean` remain unmodified and are not invoked by this helper job. Their Git blob IDs and SHA256 values are recorded before and after execution. Formal Conjectures receives only a copied canonical statement and the same explicit `OMAStatements` Lake library stanza used in the saved successful helper setup. The original Lake file is preserved and the staged file is hashed.

The canonical statement contains the standard admitted `main` declaration. That admission is not used as proof: every one of the 53 helper theorem axiom reports must exclude `sorryAx` and every other axiom outside `propext`, `Classical.choice`, and `Quot.sound`. The report is rejected if an axiom entry is missing or duplicated.

## Mathematical scope of the new theorems

`Packing35.Unit446Review.checkedSteps` checks the 53 explicit RUP derivation steps. `lastClause` checks the final unit clause. `unit446` concludes `v 446 = false` from satisfaction of 1,097 explicit initial clauses. The nine leaf assumptions were discharged in the supplied source, but the theorem still assumes its initial clause database; it does not prove that every physical packing induces a satisfying assignment of those clauses.

`Packing35.ComponentReview.uncovered_of_closed_small` proves that a region smaller than a tile cannot meet a packing tile if every intersecting tile is contained in the region. `subset_holes_of_closed_small` additionally uses coverage-or-hole information to place the region inside the holes. `impossible_of_catalog_separator` derives a contradiction from membership of the holes in an explicit catalog plus a separator excluding every catalog pattern. Closure, coverage, catalog membership and separator are hypotheses, not recovered geometric facts.

The original five modules provide conditional finite-bound, encoding and checked-trace bridges. None of these seven files removes the separate physical-to-inlined-CNF obligations, all remaining clause prerequisites, the global catalog semantics, transpose normalization, or the other 39 hole-budget cases. No `official_checked`, publisher-ready file, lease release, new proof submission, or root acceptance is appropriate for this helper job.

## Workflow and resource review

The only trigger is a push to `verification/math-fleet/20261204-c3333-53e3f53c6189` touching the workflow or one of thirteen explicit packet/workflow paths. A second job-level repository and exact-ref guard prevents execution in another repository or branch. The workflow has `contents: read`; there are no write credentials, API mutations, schedules, pull-request triggers, or dispatch trigger.

Pinned `actions/checkout` calls materialize their explicitly requested sparse paths. As directed by root, `GIT_NO_LAZY_FETCH` is not set during those intended checkout actions. It is set in the execution shell, every subsequent local Git binding check, and the compiler container. There are no REST tree/contents loops or subsequent implicit source fetches by the verifier.

Runtime, Formal Conjectures checkout and output belong to this fresh hosted job. No existing shared runtime is touched. An exclusive `flock` descriptor covers the private runtime for the whole execution, and workflow concurrency serializes this verification group without canceling an in-progress job.

Dependency acquisition happens before helper compilation. All nine installed package HEADs must match the exact frozen Lake manifest. The helper compiler then runs with `--network none`, read-only source/formal/toolchain mounts, dropped capabilities, no-new-privileges, a 256-process limit, 6 GiB memory limit and two-CPU limit. Only the output directory and a bounded temporary filesystem are writable. Lean uses `-j1`.

The absolute shell deadline is 3,300 seconds. Helper compilation has a separate 1,500-second absolute budget, individual module limits, a 180-second axiom-audit cap and a 512 MiB free-space reserve. `Unit446Review` has a 1,200-second module cap because its unchanged source disables Lean's heartbeat counter; the external wall deadline remains enforced. On timeout, the Python driver terminates the process group. The outer shell and workflow supply additional termination bounds.

All workflow step timeouts sum to 76 minutes, below the 80-minute job bound. The execution step is capped at 57 minutes; final receipt creation has one minute; artifact upload has five minutes and `if: always()`. Partial setup or compilation results remain failures with an explicit unaccepted status and are still eligible for upload. Job cancellation or platform failure can interrupt artifact upload; the workflow does not claim otherwise.

## Static checks completed

Python AST parsing, Bash `-n`, YAML parsing, exact source hash/size checks, original Git object comparison, the 53-theorem inventory, prohibited helper token checks, exact branch/path guards, read-only permission checks and timeout arithmetic all passed. The static helper-token guard strips nested comments and strings before checking `sorry`, `admit`, `native_decide`, new axiom declarations and execution escape tokens. It supplements the exact frozen bytes and future kernel/axiom results; it is not a general Lean parser or an independent proof of compilation.

The two new files remain uncompiled in this packet. Any later compile error should be preserved as a concrete receipt before changing the source and creating a newly hashed review packet.
