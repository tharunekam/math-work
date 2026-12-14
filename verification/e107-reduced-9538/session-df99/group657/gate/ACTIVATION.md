# Group657 activation handoff

Parent integration only; this preparation has not activated a workflow.

Source commit: `e7bf28bb9255e99bf4d62338e1addb9124ac228d`.
Upstream commit: `da51d4458a976a62ad5e55c6beb445ecf0820e9d`.
Atomic claim: `6f2b26ae6b8ac036ea79c675fb952be67cda6e81`.

| Prepared file | Repository destination | SHA256 |
| --- | --- | --- |
| `check.py` | `verification/e107-reduced-9538/session-df99/group657/gate/check.py` | `94bb2ca5e5908a71d47a060a5507ca7fe396b8c9f5887f9758adc7a8e7263deb` |
| `request.json` | `verification/e107-reduced-9538/session-df99/group657/gate/request.json` | `b6e508158352b014bf8a05d57ea1a74fad7affbb6c97cac3c926f3cd5c865f38` |
| `e107-packet-group657-df99.yml` | `.github/workflows/e107-packet-group657-df99.yml` | `5c1c1062832ee9930f2118441f19bf6ceaadde3412ce5ce64e1d05f19e3d47fe` |

After independent final-gate review, integrate these three exact files and retain
the listed evidence. Commit with session sess-20261214-0410-df99, pull with
rebase, and push without force to the existing E107 problem branch. The
workflow's exact push/path trigger starts the run; no dispatch is needed.

Bind the actual run and artifact to the resulting Git commit. Claim Group657
acceptance only after the complete seven-stock/seventeen-native gate passes all
twenty-one exact types, thirty-seven standard-only axiom reports and forty-one
commands. Preserve failure evidence for any rejected or incomplete stage.
