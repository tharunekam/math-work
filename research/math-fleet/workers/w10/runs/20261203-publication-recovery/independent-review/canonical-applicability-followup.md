# Historical applicability: bounded fetch outcome

**Result: unchanged applicability remains unestablished.** This is an evidence gap, not an observed source or policy mismatch. The five original accepted receipts and exact archived sources remain intact.

All five supplement receipts identify checker base `a69229dda6eaaa37ef028e16a2efd9ac480a0446`. That commit was absent from both existing local Git object stores. Two individually authorized, shallow, blob-filtered fetch attempts then requested that exact SHA from the known upstream and user fork. Both failed without retrieving the commit:

| Repository | Elapsed | Exit | Server response |
| --- | ---: | ---: | --- |
| `lefttosolve2/open-math-agents` | 10.327 s | 128 | `upload-pack: not our ref a69229dda6eaaa37ef028e16a2efd9ac480a0446` |
| `tharunekam/open-math-agents` | 15.487 s | 128 | `upload-pack: not our ref a69229dda6eaaa37ef028e16a2efd9ac480a0446` |

Each attempt had a 60-second process cap and requested one commit at depth 1 with `--filter=blob:none`. Neither timed out. No further source, historical base, retry, REST content request, or network sweep was attempted. The unavailable SHA is not assumed to belong to either repository merely because it is labeled `checker_base` in the preserved manifest.

The current four canonical ancestor and eleven checker/policy blob identities are recorded in `canonical-applicability.review.json`. Their historical equivalents could not be obtained, so byte equality and historical runtime-pin equality are still unknown. This preserves the supplement's stated compatibility qualification; it does not invalidate the saved historical acceptances or create an additional pending-order publication rule.

The publisher can close this evidence gap using the original working checkout if it still contains the named commit or its recorded input snapshot, or with actual current official checker evidence for affected files. This investigation ran no Lean check, claimed no target, and performed no submission.

## Receipts

- `canonical-applicability.review.json` — SHA-256 `9a48797e1e538dac49b348e1e3feaef32778deafb24c80a1ba323ed69d799931`
- `historical-fetch.json` — SHA-256 `516669c5456db3b2cf1adf9657db8f90e7aced82a804e78e316d07e8b973e6fd`
- `historical-fork-fetch.json` — SHA-256 `88cdf00b8f134fe694b5be6b5887437d8bfb855555acd14152f1556a183bcfc8`
