# Green14 second-wave branch preparation

All 24 proposed sources have separate fresh positive hosted kernel verdicts and completed receipt audits in run 47434820078. The proposed PR body links all 24 jobs and uses upstream’s full-path table notation. Its SHA-256 is `85fda60c92870f81ed846185899277222842ea650ad4e8c03bf4ff0dd6a98140`. All six reductions are conditional. Two of them have every required direct proof in this batch.

The historical signed submission `7719e93de7a058b756cf5aac` supplied these sources. Their original signed dispositions are retained in the existing 73-file manifest. The clean diff includes six reductions plus eighteen proofs. It has no destination path in common with upstream PR #193849 or the historical W10 leaf 11229. The W10 leaf uses reduction 11248 as a prerequisite.

| Required canonical first-wave reduction | New reduction | Proofs |
| --- | --- | --- |
| 11236 | 11233 | 11182, 11183, 11184, 11185 |
| 11236 | 11235 | 11187, 11188, 11189 |
| 11249 | 11238 | 11194, 11195, 11196 |
| 11249 | 11243 | 11201, 11202 |
| 11249 | 11244 | 11215, 11216, 11217, 11218 |
| 11249 | 11248 | 11226, 11227 |

Against observed canonical `ce98d63c9d6ead9f156e54ad41b1d789abac664f`, original acceptance receipts and source hashes were checked. All 16 locked inputs and the upstream batch driver were unchanged. The isolated construction used a hypothetical parent with the nine original bytes of PR #193849. Its prospective 24-file diff and both phase trees were independently read back.

| Local simulation object | Git identity |
| --- | --- |
| Hypothetical parent | `152827ef83df291fb73e60e8b353b34d559ea8d9` |
| Intermediate reduction tree | `f4aad089bd71c3646aa56d45768dc66ff29da12c` |
| Full submission tree | `1c1ea87dd9446dfceb24dd22172f1d845c98d528` |
| Local simulated head | `788ba94f286cc58ad9039ac7852bf8f15cb35ec1` |

Run `construct.py <actual canonical SHA>` from the workspace after the two accepted parents appear with the required blobs. This mode requires both canonical parents, checks current candidate and ancestor direct-proof occupancy, and refuses changed input pins. Refresh signed and PR filing priority, active ownership and exact-head PR state before filing. The canonical worker’s grouped queue does not expose a per-file verdict until it reports the batch or its files appear on main. This dry run has no upstream filing or branch.
