# MO316208 official single-file check

**Status at 22:48 UTC on 4 December 2026.** The verification entry point is the stock upstream `tools/check.sh proofs/mo-316208.lean <absolute-verdict-path>`. It accepts one proof file and writes the official verdict. The checked math-work workflows do not expose a generic MO316208 request trigger. The existing W09 and W04 hosted requests bind different targets in their drivers. A positive export can go to the original W09 owner for this command on a provisioned Lean host. The current session has no local Lean/Lake installation. No cap, exported proof, request submission, hosted run, checker verdict or publication is recorded here.

## Source and runtime pins

The archive branch is `research/math-fleet/w09`, observed at `998114cb5f685b65ee0d76b2f8aba8d8dd9ec030`. The W09 owner can preserve an actual proof under `research/math-fleet/workers/w09/runs/<owner-selected-run>/proofs/mo-316208.lean`. Pin the resulting *commit, file blob, byte count and SHA-256* when it exists. The stock checker reads the separate canonical path `proofs/mo-316208.lean` in the detached upstream checkout. The current research-support and older helper commits contain no full candidate.

| Input | Pinned identity |
|---|---|
| math-work guides | `5b83bc73a354b1272dcdb1a5108a180352365231` |
| Canonical upstream checkout | `lefttosolve2/open-math-agents@34efd4c0263d5202e8a6b36b389bf3718f9ce2ec` |
| Upstream trees | tools `ff744ae408df214f4bc01bdc9f7de86c2468d33c`, data `c1ab09d0be90481a71e918527c46f4fc6e2bcf90` |
| Catalog | `data/catalog.json`, Git blob `a9ce8999fa8f93813d0477e74a15f82f63133996`, identical to W09's verified December 4 catalog |
| Registered prerequisite | `statements/mo-316208.lean`, 1,441 bytes, Git blob `ccbeb62b02bc08dac572c0ae55fe2260a2d369db`, SHA-256 `5a6804f9fea29d0912b76be62cf5b75b6098d57eb7e1e5e494dbb4cd7f35c166` |
| Stock checker and linter | `tools/check.sh` SHA-256 `28dd2e8934f27c1029a5b8a24637c8c8082c22171a6688e9ca36c373f9854fcf`; `tools/lint.py` SHA-256 `177a1cef5ed2f5dee19bd66cac0d1c0d11e73b1f4c05aa939248cfd7462f9d0f` |
| Staging and axiom audit | `tools/oma_stage.lean` SHA-256 `ccf2bd27bc87570ee91426abbac757757239c7a3087beacadca12d784c4610f4`; `tools/oma_audit.lean` SHA-256 `d473a98797e10a52126c5960dcdd64c54fe1fb85124b8c4abecb6428d8da820f` |
| Formal Conjectures | `google-deepmind/formal-conjectures@9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Lean | `leanprover/lean4:v4.33.1`, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; W09's Linux release archive SHA-256 `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474`; FC `lake-manifest.json` SHA-256 `c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9` |
| Exporter | `cap-prefix-review/export_mixed_q.py` SHA-256 `8fef853c8e7b843d3cd1cdf8ac49519fb4a45a14b3145c20e0eb8d2cc7bb9c5f` |

At this canonical commit the statement existed and the proof path returned 404. Recheck the canonical head and relevant checker, catalog and prerequisite bytes at the time of the actual run. Record any changed pins. The statement already imports Mathlib and is the registered definition of the problem. The export imports `OMAStatements.S_mo_316208` and proves `theorem OMA.solution : type_of% @OMA.S_mo_316208.main`. Using the registered theorem as evidence for itself would introduce its placeholder axiom. [Canonical statement](https://github.com/lefttosolve2/open-math-agents/blob/34efd4c0263d5202e8a6b36b389bf3718f9ce2ec/statements/mo-316208.lean) · [Stock checker](https://github.com/lefttosolve2/open-math-agents/blob/34efd4c0263d5202e8a6b36b389bf3718f9ce2ec/tools/check.sh) · [Repository procedure](https://github.com/tharunekam/math-work/blob/5b83bc73a354b1272dcdb1a5108a180352365231/FLEET_SETUP.md#automatic-publication)

## Owner handoff template

This JSON is an **unsubmitted evidence template** for W09. No workflow watches it. Only a confirmed positive 48-permutation output is a valid exporter input. An actual export must meet the 524,288-byte limit. Generate to a new file with `python3 cap-prefix-review/export_mixed_q.py <verified-replay.json> --out <new-proof-file>` and retain its JSON output. A successful export reports that Lean and the official checker have yet to run.

```json
{
  "purpose": "verify the full registered MO316208 theorem",
  "publication_owner": "w09",
  "evidence_repository": "tharunekam/math-work",
  "evidence_branch": "research/math-fleet/w09",
  "evidence_commit": "<actual immutable commit containing the exported proof>",
  "evidence_path": "research/math-fleet/workers/w09/runs/<run>/proofs/mo-316208.lean",
  "proof_path": "proofs/mo-316208.lean",
  "proof_git_blob": "<git hash-object of actual exported bytes>",
  "proof_sha256": "<SHA-256 of actual exported bytes>",
  "proof_bytes": null,
  "replay_sha256": "<SHA-256 of the verified 48 actual permutations>",
  "exporter_sha256": "8fef853c8e7b843d3cd1cdf8ac49519fb4a45a14b3145c20e0eb8d2cc7bb9c5f",
  "checker_revision_at_preparation": "34efd4c0263d5202e8a6b36b389bf3718f9ce2ec",
  "statement_blob_at_preparation": "ccbeb62b02bc08dac572c0ae55fe2260a2d369db",
  "verification_requested": false,
  "official_checked": false,
  "publication_ready": false
}
```

## Exact-byte invocation and receipt

Use a clean, disposable checkout of the complete pinned upstream tree and a disposable writable checkout of the pinned Formal Conjectures project with its pinned Mathlib cache. The stock checker stages merged Lean libraries and writes into the Formal Conjectures project. The documented setup command on a provisioned host is `tools/oma.sh setup`. W09's successful host separately verified the Lean release and each Lake dependency revision, then ran `lake exe cache get` in the FC checkout. W09's previous successful runtime smoke is historical evidence. [W09 runtime receipt](https://github.com/tharunekam/math-work/blob/998114cb5f685b65ee0d76b2f8aba8d8dd9ec030/research/math-fleet/workers/w09/runs/20261203T2325Z-continuation/runtime/readiness.json)

From the upstream checkout, set `OMA_FC` to the absolute prepared FC checkout, `EVIDENCE_REPO` to a math-work checkout containing the request commit, `RESULTS` to a new absolute directory, and `EVIDENCE_COMMIT`, `EVIDENCE_PATH`, `PROOF_BLOB` and `PROOF_SHA256` from the actual handoff. Running the following commands provides the per-file check without invoking the publisher.

```bash
set -eu
export OMA_FC
proof=proofs/mo-316208.lean
mkdir -p "$RESULTS" proofs
test ! -e "$proof"
git -C "$EVIDENCE_REPO" show "$EVIDENCE_COMMIT:$EVIDENCE_PATH" > "$proof"
test "$(git hash-object "$proof")" = "$PROOF_BLOB"
printf '%s  %s\n' "$PROOF_SHA256" "$proof" | sha256sum --check
test "$(wc -c < "$proof")" -le 524288
test "$(git -C "$OMA_FC" rev-parse HEAD)" = "$(jq -er '.meta.upstreamCommit' data/catalog.json)"
python3 -I tools/lint.py "$proof" data/catalog.json > "$RESULTS/lint.json"
rc=0
bash tools/check.sh "$proof" "$RESULTS/verdict.json" > "$RESULTS/check.log" 2>&1 || rc=$?
printf '%s\n' "$rc" > "$RESULTS/check.exit"
printf '%s  %s\n' "$PROOF_SHA256" "$proof" | sha256sum --check
test "$rc" -eq 0
jq -e '.ok == true and .verdict == "accepted" and .file == "proofs/mo-316208.lean" and .type == "proof" and .polarity == "proof" and .theorem == "OMA.solution" and .decl == "OMA.S_mo_316208.main" and .target == "type_of% @OMA.S_mo_316208.main" and .imports == "OMAStatements.S_mo_316208" and .prerequisite == "statements/mo-316208.lean" and .reason == "kernel accepted; axioms within propext, Classical.choice, Quot.sound"' "$RESULTS/verdict.json"
(cd "$RESULTS" && sha256sum lint.json verdict.json check.log check.exit > SHA256SUMS)
```

Preserve the candidate bytes, tool/input pins, checker exits, raw verdict bytes and log. The stock checker performs its own lint, type guard and axiom audit. It allows up to 1,200 seconds to build the imported module and 1,800 seconds to compile the candidate. Read the actual axiom report in the verdict log and verify every reported axiom is among `propext`, `Classical.choice` and `Quot.sound`. An independent reviewer should compare the proof SHA-256 and original verdict to the immutable archive before the W09 publication handoff. A timeout or setup failure needs its actual stage and diagnostics.

## Historical hosted evidence and request boundaries

| Lane | Exact request and evidence |
|---|---|
| W09 MO503885 | On branch `codex/3dc47d81/mo503885-current-check`, the push filter is solely `.github/workflows/mo503885-current-check.yml`. Workflow commit `d8f81c5124cccdac3a86e97250cb9a4eaec3e429`, workflow SHA-256 `471a02c6f5ef94bfd40331513ceb266b78714cbf325baa75181ed8a1a97a69cd`. The driver fixes the target, 35,343-byte proof, SHA-256, Git blob, proof source commit, sparse input paths, canonical statement and expected assertions. Run `47234258189`, job `144709049897`, produced raw verdict SHA-256 `134b77f03183a5d7e07969e5620ac6a5a27b53ad4aca46b239488da9ced1913f`. |
| W04 Erdős H3 | On `research/math-fleet/w04`, the sole trigger is `research/math-fleet/workers/w04/runs/20261203T145744Z-erdos1052-h3-recovery/hosted-verification/request.json`. Event commit `0b70b486a2bc9841788d944ed7bd33773e52141e`. Request schema 1 binds approval, exact target, head, parent, tree, raw commit, inputs, runner and workflow digests. The runner enforces that Erdős target and one 8,318-byte proof. Runner SHA-256 `fb339ccc15391750969c1ee9e572f8423d1dbd5268ec995e028d33499662c08e`, workflow SHA-256 `6f876f69e8f26f69e6be2abed754c95ece1177479cf42aef16c5107b0579922a`. Run `47148912164`, job `144404562499`. |
| MO316208 native search and catalog helpers | The W09 Q7 workflow observes its own `native-search-0208/SEARCH_QUEUE.json` for cap search. The Northwest hosted repair is a conditional A214294 helper. Neither invokes an official check on arbitrary MO316208 proof bytes. The hosted fleet coordinator runs the lease planner. The automatic publisher's intake validates a previously accepted per-file receipt before selecting the proof. |

The W09 action artifact is `mo503885-current-check-47234258189-1`, ID `15787542207`, ZIP SHA-256 `0863db0707ad26207a74ec76a6423bf77bbef40783f5cccf57be9e6852e9f30b`. Its raw verdict was also recoverable from the one `RESULT_VERDICT_BASE64:` line in the official job log. The W04 action artifact is `w04-erdos1052-h3-0b70b486a2bc9841788d944ed7bd33773e52141e-1`, ID `15747873548`, ZIP SHA-256 `c02192233b1bfa9c614947abdf9807654c9104ada5732933c0751b9b75bc5d89`. For an actual hosted run, obtain the final job from `GET /repos/tharunekam/math-work/actions/runs/<id>/jobs` and the artifact ID and archive digest from `.../actions/runs/<id>/artifacts`. Download through the ordinary authenticated artifact endpoint or the run page, verify the archive digest, and preserve the raw verdict's own SHA-256 separately. Retain the raw bytes even if a parsed summary is also saved. [W09 job](https://github.com/tharunekam/math-work/actions/runs/47234258189/job/144709049897) · [W09 durable raw verdict](https://github.com/tharunekam/math-work/blob/5e36f00ed6167ae079003208db3d053c1e77e6cc/research/math-fleet/workers/w09/runs/20261204T0005Z-support-3dc47d81/official-verdict.json) · [W04 job](https://github.com/tharunekam/math-work/actions/runs/47148912164/job/144404562499) · [W04 immutable request](https://github.com/tharunekam/math-work/blob/0b70b486a2bc9841788d944ed7bd33773e52141e/research/math-fleet/workers/w04/runs/20261203T145744Z-erdos1052-h3-recovery/hosted-verification/request.json)

After a real acceptance of MO316208, W09 retains responsibility for the source review, fresh filing-order checks and established publication path. Record canonical completion only after the matching proof lands on upstream `main`.
