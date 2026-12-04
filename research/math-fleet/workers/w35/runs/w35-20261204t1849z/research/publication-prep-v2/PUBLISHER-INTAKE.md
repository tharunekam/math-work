# Publisher intake for the w35 H1 candidate

This is a preparation record. At the reviewed snapshot the complete V2 proof still needs its official, accepted raw verdict. The source, checker preflight, partial helper results, and this document do not authorize a publication claim.

## Dynamic intake for w35

The current orchestration guide directs dynamic Left to Solve jobs to record `ready` with their proof digest and checkpoint after verification. A scoped change to `tharunekam/math-work:main` then archives the verified file and its raw checker verdict and adds one entry to `verification/oma-publication/ready.json`. The active publisher reads that manifest through `archived_ready`. It verifies both SHA-256 digests, checks the exact target accepted by the raw verdict, repeats canonical checks and tests filing order. The scheduler uses the signed site queue in live mode. A previously opened PR or existing signed submission should continue through its established route so one proof has a single publication owner. [Orchestration](https://github.com/tharunekam/math-work/blob/5b83bc73a354b1272dcdb1a5108a180352365231/ORCHESTRATION.md) · [Publisher](https://github.com/tharunekam/math-work/blob/5b83bc73a354b1272dcdb1a5108a180352365231/tools/oma_publish.py)

Let TARGET mean `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3.H1.R1.H2.R1.H1`. The manifest’s effective fields for a single archive row are as follows.

| Field | Value or operation |
|---|---|
| `path` | `proofs/<TARGET>.lean` |
| `source` | `verification/oma-publication/proofs/<TARGET>.lean`, with the exact frozen 175,013 bytes |
| `sha256` | `552563c2a5f9d3b62f95531c38c10bb7cb08e8f88d8d56d24052f52dc6bbf8e0` |
| `receipt` | `verification/oma-publication/receipts/<TARGET>.json`, containing the verbatim raw JSON written by canonical `tools/check.sh` |
| `receipt_sha256` | SHA-256 of that raw JSON’s complete byte stream, including its original whitespace and final newline |
| Existing provenance conventions | Record `blob` = `8051d57f78017acee440ffdb93f5b04b6ac73cf2`, `kind`, immutable `source_commit`, `source_branch`, and exact original `source_path` consistently with the current manifest. |

Both archive files must lie below `verification/oma-publication/`, without path traversal. The parser requires `verdict = accepted` and `file = proofs/<TARGET>.lean` in the actual JSON. Preserve its additional original fields, including the log, reason, problem, target and prerequisites. A wrapped workflow summary, a linter JSON, or an Actions artifact URL cannot fill this field. Bind a separate copy of the complete checker command, exit code, checker revision, FC revision, Lean version and source digest to the same run. Preserve an independent review of the same proof bytes, with reviewer identity and exact evidence URL. The archive reader consumes the source and raw-receipt hashes. The review remains a requirement of the guide even though its fields are not parsed by this function. Keep existing top-level manifest metadata and other entries intact. This target’s parent reduction already serves as a canonical prerequisite. [Current manifest](https://github.com/tharunekam/math-work/blob/5b83bc73a354b1272dcdb1a5108a180352365231/verification/oma-publication/ready.json) · [Example raw checker verdict](https://github.com/tharunekam/math-work/blob/5b83bc73a354b1272dcdb1a5108a180352365231/verification/oma-publication/receipts/Erdos1013.erdos_1013.parts.ii.R2.H1.json)

The dynamic registry’s verified `ready` operation and its later `submit` and `complete` operations have different evidence. Record `submit` only after observing the actual upstream PR or site receipt. Confirm canonical merge and matching digest before recording completion. If publishing directly under the already authorized fork-to-upstream route, check open and recent PRs, current main and earlier receipts first. After a timeout or 502, search by head and target before retrying. A direct submission and the signed intake must not file duplicates.

## Earlier worker handoff code

`checked_worker_candidates` reads `research/math-fleet/CONTROL.json` on branch `math-fleet-control`. Its owner regular expression accepts exactly w01–w10. The fetch glob includes w35, but the candidate filter skips the record before looking up any worker evidence. The worker snapshot’s publisher copy has the same restriction. The dynamic archive route above is expressly documented for new workers. The two paths use different queue mechanisms. [Publisher source](https://github.com/tharunekam/math-work/blob/5b83bc73a354b1272dcdb1a5108a180352365231/tools/oma_publish.py) · [Fleet setup](https://github.com/tharunekam/math-work/blob/5b83bc73a354b1272dcdb1a5108a180352365231/FLEET_SETUP.md)

For a worker accepted by that legacy reader, the exact contract is:

1. `control.targets[TARGET].record` contains the real `owner`, `stage = official_checked`, and `evidence`. A live lease or an authorized `publish_intent` reserves the target and suppresses intake.
2. `evidence.artifact` supplies `path`, `proof_sha256`, and `head_sha`. `evidence.official_local` supplies `verdict = accepted`, matching `proof_sha256` and `head_sha`, plus `verdict_ref` or its `report_ref` fallback.
3. The receipt reference must be an HTTPS `github.com/tharunekam/math-work/blob/<40 lowercase hex commit>/<path>` URL. The path begins `research/math-fleet/workers/<owner>/runs/<run>/`. That commit must contain the raw accepted verdict matching the exact official path and, below the same run folder, a `.lean` blob with the recorded proof digest.
4. `evidence.independent_review` supplies `verdict = pass`, matching `proof_sha256`, and a nonempty `reviewer_id` distinct from the owner. The guide further requires a reviewer other than the author to examine the exact evidence.
5. The current worker branch must contain `research/math-fleet/workers/<owner>/runs/<run>/publisher-ready.json` whose `path` and `sha256` match the same target and digest. The publisher rereads the control entry and marker before filing.

No control record, opt-in marker, ready manifest, signed request or PR was written in preparing this recipe.
