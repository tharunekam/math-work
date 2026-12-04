# W08 finite matching helpers — hosted Lean receipt review

Lean 4.33.1 compiled four modules at `tharunekam/math-work@c1d6cb5194b1edb8b0090d14748cccecc0cb0c8e`. Each of the nine named theorem audits exited successfully and reported exactly `propext`, `Classical.choice` and `Quot.sound`. The result covers the sharp finite forced-zero cost bound, its equality example and the identification of the minimum with the cost expression in the registered Wästlund statement. The global zero-exclusion conjecture remains open. [Hosted check, run 47251206068, attempt 1, job 144767084230](https://github.com/tharunekam/math-work/actions/runs/47251206068/job/144767084230)

## Receipt and source binding

I reviewed the hosted output separately from the Lean source authors. I extracted the single timestamped runtime line beginning with `HELPER_RECEIPT_BASE64:` from the saved job log, required valid base64 and wrote the decoded bytes directly to `receipt.json`. Its 2,563 bytes have SHA-256 `5490c7390208b2dc03bbce829d1c808c81da98a77925aca384384db3b7ba46fb`, matching the single timestamped runtime `HELPER_RECEIPT_SHA256:` line. The receipt identifies the repository, exact source commit, run and attempt above. The saved job log is 64,865 bytes with SHA-256 `41142d8133785d62b069102dedc7b77e68847baa4a45348413aeedd213bb6806`. [Receipt](receipt.json) · [Job log](run3-job.log)

For each row I compared the local source bytes with the workflow manifest, the decoded receipt and the separate successful compilation line in the job log. I checked the nine fully qualified theorem names, the audit exit code of zero and the complete reported axiom list against nine separate timestamped Lean output lines. All names below are in namespace `ForcedZeroMatching`.

| Module | Source bytes | Source SHA-256 | Audited theorems |
| --- | ---: | --- | --- |
| `ShiftAverage.lean` | 1,071 | `6fb1c3c63e841a0c4b63b1d7f9e7977b5e65603ca096798904f0da3b4220cd8a` | `shiftSum`, `shiftAverage` |
| `ForcedZeroMatching.lean` | 10,331 | `48bd6be9e6f36cea56d4ff8a307f5dcc1d4bf0e0b9742328b97df0698422f79c` | `minimum_le_cost`, `minimum_le_forcedZero` |
| `RegisteredCostBridge.lean` | 1,276 | `c4bf057da443a05c3382874a2c62e764f10169ae3e2dab37b91c9ae4be12c2d6` | `minimum_eq_registeredCost`, `registeredCost_le_forcedZero` |
| `ForcedZeroOptimal.lean` | 2,794 | `ab3cee5aa45e98f9613325aa5bf87d1463324dcad0055c0d6de58f6e666a0b66` | `extremalBoard_cost_lower`, `extremalBoard_sum`, `minimum_extremalBoard` |

## Compiler environment and artifact

The recorded Lean release is 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The log reports successful SHA-256 checks for the release archive and the Lake manifest, the exact Formal Conjectures checkout, and Mathlib checking out the revision below. I compared the five environment pins in the receipt with the workflow and the previously preserved checker environment.

| Item | Value |
| --- | --- |
| Lean Linux archive SHA-256 | `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235` |
| Formal Conjectures commit | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib commit | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Lake manifest SHA-256 | `c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9` |
| Checked workflow file SHA-256 | `e2ede5491ccec25d17cb253f4808c814e968bb8d478bff8f701388dac540b20f` |

The upload step reported artifact ID `15801925875`, size 17,749 bytes and archive SHA-256 `d07d0a26cd3ac8d2c188b45c3e2ab0468c28846a0f1db4254d27c6c219cf8ae5`. Those archive details come from the upload step. The receipt recovery and declaration audit above used the saved job log directly. [Hosted artifact](https://github.com/tharunekam/math-work/actions/runs/47251206068/artifacts/15801925875)
