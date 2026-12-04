# Independent hosted Lean helpers: v4 source and console review

## Status and prelaunch replacement

This is a new, separate packet prepared offline. **No Lean compiler, network request, hosted workflow, official checker or publication action was executed by this preparation.** The frozen `hosted-lean-review` v1 packet was verified against its manifest and remains unchanged. Its manifest SHA256 is `9c6dd7588af0e631e1171fad59385bc5585047f364d8fda1f4fbf0cc4e18a7d8`; its request SHA256 is `03ef932a1b9eff3331e91b45a83c920b1da71678ec6c549a8a14ae6ac49e9ccd`.

The frozen v2 manifest SHA256 is `eb1c42a4f6c4a5c44cc938c31ab0b46108f5ce6ee3b18bba7887ec2e7f4632a1`; its request SHA256 is `b06b72432340ec63869f1d13928ac2528273b2503402a9ac2f2a971b2b9478e3`. V2 was verified against its complete manifest and remains unchanged.

The frozen v3 manifest SHA256 is `2e4d61abfece2be6b71cc5e3316d94b8ee04a23cfdce8407936d860d0ef2b750`; its helper-request SHA256 is `e6069bc58af0a3211e5579b404f4e1692fce617d9c67820463d77e169c8d3a81`. V3 remains unchanged.

V4 replaces the still-unlaunched v3 packet at the same remote `hosted-lean` prefix, on the same verification branch, with the same workflow path and concurrency group. It must not create a second, parallel or duplicate helper job. Root owns publication after the shared GitHub gate permits it. The next proof acceptance gate is an actual hosted Lean run and strict axiom audit.

## Receipt console observability change

V4 changes only the workflow finalizer's runtime block. The proof inventory remains ten modules and 69 reports. All Lean files, `helper-request.json`, `run_hosted.py`, `run_hosted.sh`, pins, module caps, workflow triggers, action pins, permissions, concurrency and step timeouts are byte-identical to their v3 counterparts, except for that finalizer block. The unchanged proof request and generated compiler receipts therefore retain request revision 3; the enclosing packet, provenance, static review and manifest identify packet revision 4.

Previously, the receipt command's JSON was redirected into files. Its normal nonzero result for a false receipt could also stop a Bash finalizer using `set -e`, leaving no actual receipt bytes in the job console. V4 captures that exit inside Python, with the same 45-second timeout and five-second termination grace, and emits the actual final `research-helper-receipt.json` before returning the appropriate failure status.

The console carries exactly one `HELPER_RECEIPT_BASE64=` line, a `HELPER_RECEIPT_SHA256=` line and a `HELPER_RECEIPT_BYTES=` line. All three describe the same actual file bytes. Base64 is unwrapped. The emitted JSON is bounded to 512 KiB. Only the receipt and fixed diagnostic metadata are printed; no credentials or environment dumps are added. The original source/receipt logs and the existing always-run artifact upload are retained.

A preexisting shell receipt is moved to `research-helper-receipt.before-finalizer.json` before the final receipt command runs. It cannot be confused with newly completed output if the final command fails or times out. Missing checkout or missing fresh output creates an explicit false receipt. Malformed JSON is preserved as `research-helper-receipt.invalid.json`, with its hash and length recorded in a false fallback. Oversized bytes are preserved as `research-helper-receipt.oversized.json`; the finalizer records their size but deliberately does not scan or hash their potentially large contents within its one-minute deadline. The emitted false fallback records that omission explicitly. In all cases the Base64, SHA256 and byte length describe the actual current `research-helper-receipt.json`, rather than any preserved original.

The finalizer preserves a nonzero execution status first, otherwise a nonzero helper status, otherwise the receipt command's nonzero status. A fallback or a parsed receipt whose `helper_check_passed` is not exactly true also forces failure. Missing execution status cannot become success. `HELPER_FINALIZER_EXIT=` exposes the selected status, and the Python process exits with it. Thus emitting a false receipt cannot turn a failed proof job into a successful step.

The actual finalizer block passed six offline controls in isolated temporary workspaces:

| Control | Final exit | Byte-exact decoded receipt |
|---|---:|---|
| Missing checkout, minimal false receipt | 125 | PASS |
| Actual unchanged prepared driver, empty results, explicit prior exit 37 | 37 | PASS |
| Failed fresh receipt command returning 124, stale prior receipt preserved | 124 | PASS |
| False receipt with receipt-command exit zero | 1 | PASS |
| Malformed receipt, command exit 17 | 17 | PASS |
| Receipt larger than 512 KiB | 1 | PASS |

Every control produced exactly one Base64 line and matching SHA256/length, retained failure, and omitted a private environment canary. The actual prepared-driver control generated its normal false receipt with all 69 reports missing; it invoked only receipt mode. Other synthetic drivers are labeled in `reference/receipt-console-controls.json`. The exit-124 control tests capture and propagation of that result, not elapsed timeout behavior. The control script extracts and executes the actual YAML finalizer rather than a reimplementation.

An independent read-only reviewer identified two gaps in the first draft: a false JSON object paired with command exit zero, and an unbounded hash scan of an oversized original. Both were corrected and rereviewed before the successful controls. No remaining blocker was reported. This preparation invoked no Lean, SAT search, network service or hosted job. No separate emitter file is required in the runtime packet, so the existing sixteen exact trigger paths remain unchanged.

## Exact sources and declaration inventory

The first five files were compared byte for byte with local Git objects at `d29d7f9d190fbd19a99c676c38194ee0cb184cfe`, with `GIT_NO_LAZY_FETCH=1`. The future hosted job repeats that binding against a pinned checkout before compiling these copied bytes. Original source URLs and Git blob IDs remain in `source-provenance.json`.

| Module | Theorems audited | SHA256 |
|---|---:|---|
| Geometry35 | 23 | `9a16f0da93d20fb2c068d88391e34da84ddad9b6040b1166c40b8cfdb44d915e` |
| Sinz35 | 7 | `e2bad8430e94ca0ff43cb8656fd384008f06f50d5462449e9e219cfd99aa3ba4` |
| Encoding35 | 7 | `8d9eb7354e12068395c51555c70e260463224f36507d3bd782bcdcc6c8df58d8` |
| Rup35 | 8 | `8621b695e471906b808ef2d940787be617c2817d544ffa9b672a2e10adced2f4` |
| CertificateBridge35 | 2 | `456189ae1cb2743bca27fb31b0302cc0e8bfc553ea48d3464f3f13a08b7b044d` |
| Unit446Review | 3 | `48d774771a7da8ae54538ae9701ae6b0f0455a4c956aab7106dbfd3445b8e3d2` |
| Component35Review | 3 | `332d4c30af70bec1c18f8376c62ddf1fc79b20e7ea0917b5ff40ed604a5bee78` |
| Corner9Review | 3 | `6a63ecba93427e9a568b1f8e7dbf63acc50a124ce3ffa67ecbe5f5f6228c288f` |
| Projection35Review | 8 | `cd5cb1695f6f7ac3990be65e1f4298451e73d0fbe77dc2931b6eb52ad30e9bf8` |
| RegionEncoding35Review | 5 | `927944cad349fca9f288c81cb36f640753caac4643d0c6f199754afcfa1fa791` |

The total is **ten modules and 69 distinct theorem declarations**, including 22 theorems from five new modules. `Unit446Review` is 122,207 bytes, `Component35Review` 2,684 bytes, `Corner9Review` 175,447 bytes `Projection35Review` 5,589 bytes and `RegionEncoding35Review` 7,923 bytes. All were copied unchanged from their review sources. No proof source was edited to ease compilation.

The first five modules have older saved kernel receipts. This v4 preparation did not rerun them. The proof sources, helper request and compilation driver are byte-identical to v3. All five new modules remain uncompiled, and the combined 69-report audit has not run. The hosted driver imports every requested module in its generated audit, then requires one permitted-axiom report for each exact declared theorem. Missing or duplicate reports fail the receipt.

## Review of the actual new Lean sources

The short theorem proofs were reviewed against the actual declarations they import. No concrete source-level syntax or type blocker was identified. This is an offline assessment, not an elaboration result.

`Unit446Review` uses the same well-founded clause induction as `Rup35.impossible`, then rewrites its final checked clause to the negative unit `(446, false)`. Its induction premises, zero-based clause indices and use of `validStep_sound` and `scan_at` agree with the pinned checker signatures. The saved independent source audit already decoded all 1,150 actual Lean records, mapped the 1,097 initial clauses, checked the 53 RUP steps and bound them to the external checker inputs. Those saved receipts are copied under `reference/unit-*`.

`Component35Review` uses the cardinality bound from finite-set inclusion to prove that a closed region smaller than one tile cannot meet a packing tile. Its remaining implications use explicit coverage-or-hole, catalog-membership and separator hypotheses. The actual `Finset.card_le_card`, `Nat.not_le_of_lt` and quantified hypothesis applications have compatible types on source inspection.

`Corner9Review` supplies `checkedSteps`, `lastClause` and `not_satisfiable`. Its call `impossible checkedSteps lastClause (by decide)` matches `Rup35.impossible`, with the clause function, hint table, 1,243 initial clauses and 360 derived clauses inferred from the checked arguments. The conclusion remains `Impossible db initialCount`.

The actual Corner9 numeral tables were parsed from the submitted Lean text by `review/corner9_source_audit.py`, without importing or running either generator. The table parser and valuation-based replay are adapted from the prior independent unit auditor, whose original source SHA256 is recorded. This review recovered 1,603 clause records and their hint records, verified both 256-page tables and zero padding, and compared every literal and hint with the saved compact certificate. All 1,243 input clauses match original CNF clauses without added premises or duplicate-literal normalization. Every one of the 360 derived clauses and its ordered hints matches the original LRAT additions after the explicit index map; original identifier order and liveness, including 326 deletion lines, were checked. The actual Lean tables passed a separate valuation-based positive-RUP replay using 5,882 hints, with a maximum of 168 hints per step and variables at most 475. The last clause at index 1,602 is empty. Decoded inputs and derived clauses exactly match the saved compact CNF/DRAT that the unmodified external checker accepted. This preparation verified that receipt's hash binding; it did not rerun the external checker. `reference/corner9-source-audit.json` records the result and every source hash.

`Projection35Review` defines a projection by retaining whole selected tiles that meet a region. Its eight lemmas establish subset and packing preservation, coverage equivalence inside the region, equality of projected local holes with the physical holes restricted to the region, five-cell tile size, coverage-or-hole, uniqueness of a covering tile and a conditional physical specialization of the component/catalog separator. Its set-membership proofs, disjointness orientation and explicit application of `ComponentReview.impossible_of_catalog_separator` were inspected. The exact source and its author's static receipts are included unchanged. This source does not clip footprints and does not identify a concrete enumerated DIMACS inventory with physical placements.

`RegionEncoding35Review` adds five generic semantic lemmas. `project_tile_representable` obtains an indexed representative of every selected whole tile from explicit catalog completeness. `hole_value_iff` ties the Boolean hole valuation to the actual projected local holes when the region lies in the board. `Primitive.physical` proves coverage, tile-conflict and tile-hole-exclusion clauses directly from physical packing, catalog completeness/injectivity and each primitive's geometric validity. `formula_physical` extends this to any valid finite list. `physical_not_unsat_relabel` transports the resulting satisfaction across an explicitly globally injective numeric variable map. No core-CNF-satisfaction premise is supplied.

The actual generic source was inspected specifically for universe parameters, decidability, namespace resolution, primitive clause reductions and the `CNF.unsat_relabel_iff` application. No missing `[DecidableEq ι]` argument was identified: the derived equality instance for `Variable ι` is conditional, while list membership in the propositions is not decided; operational `decide` calls compare physical finite sets of natural-number cells. The coverage proof uses the same clause-evaluation and list-membership proof patterns as the pinned `Encoding35`. Conflict clauses use catalog injectivity to turn distinct indices into distinct physical tiles before applying packing disjointness. Tile-hole exclusions contradict actual membership in `covered F`. The final relabel argument has the same hypothesis shape as the pinned `Encoding35.disproof_of_unsat`, with global injectivity supplied explicitly. These are source-level compatibility assessments; the actual generic universe elaboration, derived instance and all reductions remain compiler gates.

The author's final module is 7,923 bytes at SHA256 `927944cad349fca9f288c81cb36f640753caac4643d0c6f199754afcfa1fa791`. The final author provenance, static receipt and source-package manifest are copied unchanged under `reference/region-encoding-*`. Their exact hashes are bound in `source-provenance.json`. The carried-forward Corner9 audit and its implementation are unchanged from v2, and their bindings were reverified in v3; no new Corner9 search or external-checker run was needed.

### Remaining compile risks

The compiler still must accept concrete `decide` reductions, all theorem elaborations and all axiom reports under the frozen Lean/Mathlib release. Both table modules set `maxRecDepth` to 1,000,000 and `maxHeartbeats` to zero. Their external module caps and the shared absolute compile deadline therefore remain material enforcement boundaries. A source review or Python replay cannot predict their kernel memory or wall-time cost. Any future compile error or timeout must be preserved as an actual failed receipt before a changed source receives a new hash and packet.

## Runtime, statement and axiom binding

The runtime setup follows the saved successful W09 official job log, run [47234258189](https://github.com/tharunekam/math-work/actions/runs/47234258189), whose workflow commit was `d8f81c5124cccdac3a86e97250cb9a4eaec3e429`. The saved excerpt and full-log SHA256 remain provenance for runtime setup, not evidence that these new sources compile.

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

The statement's v1 provenance records its independent read from the local canonical tree at `9992fa76063be6acf2ee77cab39b362f7ec1d787`. V4 preserves and rehashes those exact saved bytes. The planned canonical reference `45583739...` comes from the saved successful job log; it is not claimed to be current live main. That fixed checkout and its exact trees and statement must pass binding checks in the future hosted job.

The canonical checker files `check.sh`, `lint.py`, `oma_stage.lean` and `oma_audit.lean` are not modified or invoked by this helper job. Their Git blob IDs and SHA256 values are recorded before and after execution. Formal Conjectures receives only the copied canonical statement and the same explicit `OMAStatements` Lake stanza as v1. The original Lake file is preserved and the staged file is hashed.

The canonical statement contains the ordinary admitted `main` declaration. Its admission is not accepted as proof: every helper theorem must exclude `sorryAx` and every axiom outside exactly `propext`, `Classical.choice` and `Quot.sound`, including transitive dependencies. All 69 reports must be present once each.

## Mathematical scope and remaining obligations

`Unit446Review.unit446` concludes `v 446 = false` from satisfaction of its 1,097 explicit initial clauses. Its nine original solver assumptions are discharged, but the premise database remains an explicit hypothesis. `Corner9Review.not_satisfiable` refutes its 1,243 explicit input clauses. Neither certificate theorem proves that every relevant physical packing induces the required satisfying assignment.

`Component35Review` supplies general closure and catalog implications. `Projection35Review` supplies a full-footprint physical projection and derives tile size, coverage and local physical holes from the official packing definitions. In its final conditional theorem, component closure, membership of the actual domain-hole pattern in the catalog and the finite separator remain explicit. It does not prove catalog completeness or a concrete placement/overlap/counter encoding.

`RegionEncoding35Review` supplies a generic physical model for its valid core clauses. Applying that result to the saved numeric input still requires a complete, injective whole-footprint catalog, a region inside the board, every primitive's geometric validity, an injective numeric code and exact clause-by-clause agreement with the saved input. Counter/selector assignments, budget clauses, strengthening clauses, concrete catalog classification and symmetry transport are outside this module.

The original five modules retain their finite-bound, primitive-validity and checked-trace hypotheses. The concrete physical-to-inlined-CNF identification, remaining clause prerequisites, concrete global catalog semantics, transpose normalization and remaining hole-budget cases are still separate. No full A214294 result, official acceptance, publisher-ready proof, lease release or new proof submission follows from this helper job.

## Workflow isolation and bounds

The trigger is a push to `verification/math-fleet/20261204-c3333-53e3f53c6189` touching the workflow or one of the other fifteen exact guarded paths. A job-level guard also requires repository `tharunekam/math-work` and that exact ref. The workflow retains `contents: read`, pinned checkout/upload actions, no persisted checkout credentials and no pull-request, schedule or dispatch trigger.

Intended sparse checkout actions materialize their explicitly pinned inputs without `GIT_NO_LAZY_FETCH` being set at job scope. The execution shell, subsequent local Git checks and compiler container set `GIT_NO_LAZY_FETCH=1`. There are no REST tree/contents loops or implicit verifier source fetches after setup.

A fresh job-private runtime and Formal Conjectures checkout avoid shared installations. An exclusive `flock` descriptor covers runtime setup and execution. The unchanged concurrency group serializes this single verification request without canceling an in-progress job.

Dependency acquisition precedes compilation. All nine installed package HEADs must match the frozen Lake manifest. Helper compilation then runs with `--network none`, read-only source, formal and toolchain mounts, dropped capabilities, no-new-privileges, 256-process, 6 GiB memory and two-CPU bounds. Only the output directory and bounded temporary filesystem are writable. Lean runs with `-j1`.

The resource budget is preserved from v1: a 3,300-second absolute shell deadline and a **shared 1,500-second helper compile budget, including the audit**. `Unit446Review` and `Corner9Review` each have an explicit 1,200-second module cap; each effective cap is limited further by the remaining shared budget. `Component35Review`, `Projection35Review` and `RegionEncoding35Review` have 300-second caps, original modules have 480-second caps, and the audit has a 180-second cap. These are upper bounds, not additive time reservations. A 512 MiB free-space reserve is enforced. The Python driver terminates the process group on timeout; the shell and workflow supply outer bounds.

The step timeout sum remains 76 minutes, below the 80-minute job limit. Execution has a 57-minute step cap, final receipt creation one minute, and artifact upload five minutes with `if: always()`. Setup, compile, audit or integrity failure cannot produce an accepted helper receipt. Partial logs remain eligible for upload; cancellation or platform failure can still interrupt upload.

## Offline validation and reproducibility

The packet's Python sources and inline finalizer parse, Bash passes `-n`, all JSON parses, and the workflow parses as YAML. The six console-control receipts are bound to the exact workflow, finalizer block, control script and unchanged driver hashes. Exact ten-module hashes and sizes, the 69-theorem inventory, all audit imports and reports, forbidden helper tokens, local pinned original source objects, the sixteen path guards, repository/ref guard, read-only permission, pinned actions and timeout arithmetic were checked. The five new files match their frozen review sources byte for byte. V1, v2 and v3 were verified against their complete manifests; all their files remain unchanged.

The helper source-policy gate strips nested comments and strings before checking `sorry`, `admit`, `native_decide`, new axiom declarations and execution escape tokens. It is a narrow static check supplementing frozen bytes and future kernel/axiom checks, not a general Lean parser.

`review/static_check.py` repeats the offline packet checks and can check the complete final manifest without altering it. `review/corner9_source_audit.py` repeats the actual Corner9 table and original-trace review when root's Corner9 source proof packet is present. `STATIC_REVIEW.json` and `MANIFEST.json` record preparation only; neither records kernel success.
