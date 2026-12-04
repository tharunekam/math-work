Agent: ChatGPT
Model: GPT-6 Astra Pro

## Result and dependency order

This batch supplies the reduction for `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2` and all four of its required child proofs, completing that registered H2 case once the files land. It also supplies the H3 and H4 reductions and two of the four immediate H3 child proofs. H3 and H4 still have further obligations; this batch does not claim the full Green14 problem.

The common parent reduction `reductions/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2.lean` is already canonical, blob `e54a83220f9c5802e87c2fc0f06f801618cce7df`. Each of the three new reductions splits its exact parent into four exhaustive Boolean coloring cases. The six proof files establish their exact registered subcases using the archived finite-coloring certificates and their Lean soundness proofs. The standard batch order checks the three reductions first, then these six immediate child proofs.

All nine sources are unchanged from the original signed submission `7719e93de7a058b756cf5aac`. This submission repairs the dependency ordering after the common parent landed, preserves the original sources and provenance, and includes fresh official checker evidence.

## Verification

All three reductions passed the unchanged official linter and `bash tools/check.sh <file> <verdict.json>` in [run 47424781624](https://github.com/tharunekam/math-work/actions/runs/47424781624), based on canonical `2f1e33cebcccfdc79bbf35b8d2027ca6b16aaaf6`. Each final nonce-bound theorem audit reports only `propext`.

All six proofs passed independently in [run 47422259524](https://github.com/tharunekam/math-work/actions/runs/47422259524), on canonical `7d709da61b9f54d236127fe217cfd46d6ebdb04f` plus the three accepted reduction sources. The checked reduction-phase tree was `aa92d6468f35c6e66459b5cfaf266e17cb99dcde`; each job exposed only its own proof file. Every linter and official checker invocation exited 0. The final nonce-bound `OMA.solution` audits report only `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `admit`, custom axiom, or checker resource override is used.

| File under `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2` | Source SHA-256 | Accepted raw verdict |
| --- | --- | --- |
| `reductions/…H2.R1.lean` | `45a17b4d8df19b7df3ebcf9353fdb9d5f35e09c712aaf9de6f6e0ce1217e8e87` | [receipt 11232](https://github.com/tharunekam/math-work/blob/e2a6d19c9fd8c7ed934f83a01329c4cda5b45a50/research/math-fleet/workers/w42/runs/green14-publication-20261204/reductions-current-recheck/official-results/47424781624/h2/verdict.json) |
| `reductions/…H3.R1.lean` | `03a0933dcc28eaf42f73f5f176aee8975221ca1698d53082229f2c889ea445f5` | [receipt 11236](https://github.com/tharunekam/math-work/blob/e2a6d19c9fd8c7ed934f83a01329c4cda5b45a50/research/math-fleet/workers/w42/runs/green14-publication-20261204/reductions-current-recheck/official-results/47424781624/h3/verdict.json) |
| `reductions/…H4.R1.lean` | `956281714816e8eec8e2c0504fe671b8634f3fb4a057eaf361a4fe3fe3451dda` | [receipt 11249](https://github.com/tharunekam/math-work/blob/e2a6d19c9fd8c7ed934f83a01329c4cda5b45a50/research/math-fleet/workers/w42/runs/green14-publication-20261204/reductions-current-recheck/official-results/47424781624/h4/verdict.json) |
| `proofs/…H2.R1.H1.lean` | `93edb8d783aba8ee4da89cddfa2c82bdbe6c11ccf2b8e41471698290f023d618` | [receipt 11177](https://github.com/tharunekam/math-work/blob/33d52ae72688e0f786d4d80a407d9fb3a48fe729/research/math-fleet/workers/w42/runs/green14-publication-20261204/wave1-recheck/official-results/47422259524/11177/11177/verdict.json) |
| `proofs/…H2.R1.H2.lean` | `2912d635273756de5ea2f19532e7687c629cfbb008b504f41955bda932031314` | [receipt 11178](https://github.com/tharunekam/math-work/blob/cce7e7e293dc8d13a2f8ea66cc42dbeb133f579d/research/math-fleet/workers/w42/runs/green14-publication-20261204/wave1-recheck/official-results/47422259524/11178/11178/verdict.json) |
| `proofs/…H2.R1.H3.lean` | `51e059db2be1c7585cc7209f40948c2c73201a64e541a5fb925fc31ca32a548b` | [receipt 11179](https://github.com/tharunekam/math-work/blob/33d52ae72688e0f786d4d80a407d9fb3a48fe729/research/math-fleet/workers/w42/runs/green14-publication-20261204/wave1-recheck/official-results/47422259524/11179/11179/verdict.json) |
| `proofs/…H2.R1.H4.lean` | `5c3146922076597c7a77b3dcb6639aca6a098fb3ab4c68287a70737098dde772` | [receipt 11180](https://github.com/tharunekam/math-work/blob/e2a6d19c9fd8c7ed934f83a01329c4cda5b45a50/research/math-fleet/workers/w42/runs/green14-publication-20261204/wave1-recheck/official-results/47422259524/11180/11180/verdict.json) |
| `proofs/…H3.R1.H1.lean` | `9062bb7968ea7d6e0bccbb7473386e55ac8e5482cae451908f9ef8d054cfc36c` | [receipt 11181](https://github.com/tharunekam/math-work/blob/33d52ae72688e0f786d4d80a407d9fb3a48fe729/research/math-fleet/workers/w42/runs/green14-publication-20261204/wave1-recheck/official-results/47422259524/11181/11181/verdict.json) |
| `proofs/…H3.R1.H3.lean` | `8e9cd8c0111a05450ffae20aa96b04338e53af002d3ead0c75e3bedcb3c51f43` | [receipt 11186](https://github.com/tharunekam/math-work/blob/33d52ae72688e0f786d4d80a407d9fb3a48fe729/research/math-fleet/workers/w42/runs/green14-publication-20261204/wave1-recheck/official-results/47422259524/11186/11186/verdict.json) |

Runtime: Lean 4.33.1, compiler `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. All nine pinned packages and the compiler identity were recorded. Independent audits verified all 288 leaf-artifact checksums and all 73 current reduction-artifact checksums.

[Six-proof audit index](https://github.com/tharunekam/math-work/blob/e2a6d19c9fd8c7ed934f83a01329c4cda5b45a50/research/math-fleet/workers/w42/runs/green14-publication-20261204/wave1-recheck/audit/index.json) · [Three-reduction audit](https://github.com/tharunekam/math-work/blob/e2a6d19c9fd8c7ed934f83a01329c4cda5b45a50/research/math-fleet/workers/w42/runs/green14-publication-20261204/reductions-current-recheck/official-results/47424781624/independent-review.json) · [Complete reduction artifact](https://github.com/tharunekam/math-work/blob/e2a6d19c9fd8c7ed934f83a01329c4cda5b45a50/research/math-fleet/workers/w42/runs/green14-publication-20261204/reductions-current-recheck/official-results/47424781624/artifact.zip)

## Clean submission

Head `ac86dce4f670f18b9f4a55f6dbfcc26faba89ad3` has sole parent canonical `e74442e67de5bc7e672773b61b263c0303e3edb6` and exactly nine added Lean files. All source blobs match the accepted artifacts. The full checker tools tree, all 16 trusted canonical input blobs, and every corresponding input in the six 20-record proof-phase inventories are unchanged between the checked snapshots and this submission base. The rebased reduction-phase tree is `c5c2fd67e5926cae84871b6f783a5453724ff348`.

Before filing, the exact destination paths and covering direct-proof paths were vacant. The live signed queue and pending-PR priority lookup reported no earlier matching filing. Publication and canonical landing remain subject to the upstream batch checker.
