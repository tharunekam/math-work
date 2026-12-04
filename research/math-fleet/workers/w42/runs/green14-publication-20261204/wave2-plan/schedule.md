# Green14 second recovery wave

The 24 exact archived files passed local lint against their staged prerequisites. At the canonical snapshot on December 4, 2026, 21:04 UTC, the two required first-wave reductions and all 24 candidate paths were vacant. The manifest contains each full path, blob, SHA-256, archived verdict digest, staged lint digest and Lean target. [Canonical snapshot](https://github.com/lefttosolve2/open-math-agents/commit/62b5a0b2492a8bc026f1928baf941859d42c67d8)

| First-wave prerequisite | Second-wave reduction | Child proof receipt numbers |
| --- | --- | --- |
| H3.R1 · 11236 | 11233 | 11182, 11183, 11184, 11185 |
| H3.R1 · 11236 | 11235 | 11187, 11188, 11189 |
| H4.R1 · 11249 | 11238 | 11194, 11195, 11196 |
| H4.R1 · 11249 | 11243 | 11201, 11202 |
| H4.R1 · 11249 | 11244 | 11215, 11216, 11217, 11218 |
| H4.R1 · 11249 | 11248 | 11226, 11227 |

Check each reduction against a canonical snapshot containing its first-wave parent at the recorded blob. Then add the accepted reductions together and check each eligible proof in an isolated project. This mirrors the official batch processor. The proposed four proof jobs each contain four or five independent checks with 48–53 minutes of historical checker time per job. Those timings came from earlier source versions and serve only to balance work. [Batch phase order](https://github.com/lefttosolve2/open-math-agents/blob/6969a190061b8d2eed6e108ca230ad482999dacd/tools/batch_pr.sh#L380-L415)

Recheck current ownership, filing priority, canonical descendants and ancestors before submission. A landed direct H3 proof removes 9 files from this wave. A landed direct H4 proof removes 15. A direct H2 proof affects none. Preserve the signed rejections and record any new filing or canonical landing separately.
