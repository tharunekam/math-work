# A265733 prospective file-presence census

The independent reviewer `ownership_audit` approved the five files identified below for a read-only census. The hashes describe the reviewed source. This review records no live census result.

| File | SHA-256 |
| --- | --- |
| `batch_lib.sh` | `98652dad16a3fe862f4ee94fc0f9b3dcf2ebfe09b1f8ff63bfa7f3b062c6ab99` |
| `roster.py` | `0083667f35f9a46bf8048ceb873fda6af12b9c7ad6d289372cda4f5b511c20ad` |
| `query.py` | `1864b9a638f5eaff682b2fe5f64909cd1264dcc4378c9ae7016ac440e2c52f9b` |
| `main.py` | `6baf77ca72bd027d4e4c47120a5a189756a20c33673a8498b927a734aa810c22` |
| `w10-a265733-file-presence.yml` | `0118eb08f5b5c4145234f5a502f2663ff6b4411bdcc80a7ef23833f4960be868` |

The implementation reviewer `verification_route` verified that **18 malformed GraphQL replies** were rejected, five HTTP or backoff cases stopped after one request, and three baseline-and-refresh simulations produced the expected clear, hold and incomplete outcomes. Independently, `ownership_audit` checked a mixed positive/negative reply, **19 invalid GraphQL cases**, and **four valid and 13 invalid roster cases**. The suites overlap. The roster implementer `lefttosolve_scout` also exercised the unchanged upstream Bash helper and jq with simulated GitHub and Git responses, including isolation of credentials from the Git subprocess.

The reader reports absence only for an exact public commit and tree whose explicit null has exactly one matching field-local `NOT_FOUND` error. Each query checks the known prerequisite and fork-proof blobs. The final roster and head refresh bounds the observations in time. A positive requires review of the PR diff. Historical deletions, nonbatch PRs, signed site receipts and publisher ownership require separate evidence.

The original one-query calibration in run **47263564228** remains **inconclusive** under its original error-free rule. It observed the absent canonical file as a null with a field error and resolved both positive controls. The prospective classifier uses that observation. [Calibration audit](fresh-head-probe/independent-audit.json) · [Implementation preflight](presence-ci-preflight.json)
