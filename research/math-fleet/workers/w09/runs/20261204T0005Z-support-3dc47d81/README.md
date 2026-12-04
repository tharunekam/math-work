# MO503885 current-checker completion support

This packet supports the existing full proof in [lefttosolve2/open-math-agents#179759](https://github.com/lefttosolve2/open-math-agents/pull/179759). Coordination is recorded in [math-work#55](https://github.com/tharunekam/math-work/issues/55). It does not create another mathematical submission or transfer the live w09 worker lease.

## Exact proof and scope

The proof concerns a probability measure on an arbitrary finite group whose convolution defect in the sum norm is at most 1/10. It constructs a subgroup whose uniform measure is at distance at most five times the defect. The formal argument proves the stronger coefficient 233/51, including zero defect and the endpoint 1/10. This contribution preserves the original authorship and literature qualifications of the existing PR.

- Official path: `proofs/mo-503885.lean`.
- Target: `theorem OMA.solution : type_of% @OMA.S_mo_503885.main`.
- Prerequisite: `statements/mo-503885.lean`, Git blob `766d846a1bee1d8243bebf7234a2685affe18723`.
- Original submission head: `f403620bf1a20a99985b45b44eb518d46e63532a`.
- Existing submission branch: `math-fleet/proof/41ad926b5cd950017c14af3f591409292e039432d60d3c6dc8968925967d3cfe` in `tharunekam/open-math-agents`.
- Proof size: 35,343 bytes, 862 lines.
- Proof SHA-256: `ff236abdeed6301c822a4e32f252d0c59bfa187d248f7504b77618faa41577a4`.
- Proof Git blob: `6182ecee0a8841732843a756b59befad1ba12d0e`.
- Archived source checkpoint: `tharunekam/math-work@c7b53a39daaaae582688886e2e7a648d934554e0`, path `research/math-fleet/workers/w09/runs/20261202T0452Z-mo503885-lean/proofs/mo-503885.lean`.

## Why another check is necessary

The original raw accepted verdict is preserved as `prior-accepted-verdict.json`; it belongs to the earlier official checker `93bea3b5313bc7f0cbd9bcf4f015e49684bc937f`. The current canonical checker at `45583739b5a48476aafa12295eb4ffdca4394523` changes three trusted inputs: `tools/check.sh`, `tools/lint.py`, and `tools/oma_audit.lean`. Seven other inputs in the original receipt remain identical. Therefore the earlier acceptance cannot be called a fresh current-checker verdict by byte equivalence.

The workflow `.github/workflows/mo503885-current-check.yml` performs one isolated recheck with that exact current canonical checker and the unchanged proof. It pins Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and Lean 4.33.1. It verifies the source hashes, registered prerequisite and catalog pins, invokes the unmodified official linter and checker, and uploads the proof, raw verdict, logs, and binding records as an artifact. Its GitHub token is read-only. It makes no submission or branch update outside this isolated support branch.

## Completed current-checker result

[GitHub Actions run 47234258189](https://github.com/tharunekam/math-work/actions/runs/47234258189), job 144709049897, completed successfully at workflow commit `d8f81c5124cccdac3a86e97250cb9a4eaec3e429` on 2026-12-04 UTC. The unchanged proof passed the official linter and checker pinned above. The raw verdict is `accepted`, with `ok: true`, no errors, the exact registered target, and only `propext`, `Classical.choice`, and `Quot.sound` in its transitive axiom set.

- `official-verdict.json` is the losslessly recovered raw checker output. Its SHA-256 is `134b77f03183a5d7e07969e5620ac6a5a27b53ad4aca46b239488da9ced1913f`.
- `official-receipt.json` binds the proof, prerequisite, checker, dependencies, workflow, run, job, verdict and artifact identities.
- `official-checker-job.log` preserves the actual job output and the base64 verdict used for recovery. `actions-run.json` and `actions-artifacts.json` preserve the returned GitHub metadata.
- The uploaded run artifact is `mo503885-current-check-47234258189-1`, ID 15787542207, digest `sha256:0863db0707ad26207a74ec76a6423bf77bbef40783f5cccf57be9e6852e9f30b`.
- `review/independent-verifier-review.md` records the pre-run independent audit. `review/completed-run-review.md` records the independent audit of the actual completed run.

This is a successful execution of the unmodified official checker in the isolated support repository. It does not imply that the upstream intake service has processed or merged the existing PR.

## Observed publication status

At the start of this support pass, #179759 was open and had no mathematical rejection. A files request with `per_page=1` returned HTTP 422, while the default files request succeeded and returned the exact proof blob. This does not establish a persistent source conflict or justify rewriting the submission branch.

Brave's canonical file view at commit `45583739b5a48476aafa12295eb4ffdca4394523` explicitly reported that `proofs/mo-503885.lean` was absent. The running upstream batch job was processing older filings and reporting fetch and filing-order delays. Neither fact is an acceptance or a rejection of this proof.

Preserve #179759 and its filing position. Attach this successful current-checker evidence to that existing PR and its owner. Record upstream completion only after actual official landing of these exact bytes. This support pass establishes current kernel acceptance of the existing full theorem; it makes no new authorship, cash-prize eligibility, historical novelty, or upstream merge claim.
