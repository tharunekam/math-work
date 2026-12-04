# Recovered MO341854 W11 official acceptance

The exact saved evidence verifies that [run 47236905932](https://github.com/tharunekam/math-work/actions/runs/47236905932), attempt 1, completed successfully and ran the official checker on the requested MO341854 proof. This is recovery and review of an existing hosted execution; no new checker or Lean execution occurred during this review.

| Binding | Observed value |
| --- | --- |
| Repository / branch | `tharunekam/math-work` / `research/math-fleet/w11` |
| Evidence workflow commit | `0a88287c7c49858c173045139c7d2880c020b06e` |
| Submission head | `67a0d8a2ad041598284671e9e815b16821185c24` |
| Proof SHA256 | `dfdf39d49e22a936c9b4cda659e7948264adf2db64ada12f69cb31aaca06c69c` |
| Proof Git blob / bytes | `27be221169753ea9af86f3c5033851d19e3ec38a` / 41,359 |
| Checker commit actually executed | `f821b6aec5d23c700cd82c18e23908f4a8f1167e` |
| Formal Conjectures commit | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Job / artifact | `144718240024` / `15789845755` |
| Original verdict | `accepted`; `OMA.solution`; axioms `propext`, `Classical.choice`, `Quot.sound` |
| Raw verdict SHA256 | `f2b0a9a1e21d8ef04b0b0ce551a269eacb95fbc6fdf9a5f7c0c6fa5f96ec3562` |
| Artifact ZIP SHA256 | `3d527cc44058da5499979ecc0adc91db54a23ab9485e00ef83cc4751c35c6cb6` |

## Evidence and checks

`run.json`, `jobs.json` and `artifacts.json` preserve the exact returned JSON strings from normal GitHub connector reads. `job.log` preserves the connector's decoded log text reencoded as UTF-8, including its returned BOM and newlines. `acquisition.json` identifies the exact downloaded artifact and records the acquisition hashes. The 39,358-byte ZIP digest matches both GitHub artifact metadata and the upload digest in the actual job log. All 35 checksummed member bodies match their ZIP entries and extracted copies under `artifact/`.

The actual timestamped job result equals `artifact/result.json`. The request, result, original verdict, before/after input records and archived proof agree on the requested proof. The saved read-only local Git tree result at the submission head independently binds that head to the same proof Git blob. The original checker invocation was `bash tools/check.sh proofs/mo-341854.lean <verdict path>`, with exit code zero, no timeout, and 22.674 seconds elapsed.

Runtime records before and after checking are identical: Formal Conjectures revision `9097e2f…`, manifest SHA256 `c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9`, and all nine pinned package revisions. The actual compiler record reports Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and binary SHA256 `e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550`. That binary digest is an observed hosted value, not a separately authenticated release digest. The saved lakefile diff records the official checker's OMAStatements library addition.

The complete archived driver and workflow were read. Their immutable checkout pins, original-checker command, raw-verdict handling and acceptance gates agree with the log. Their source copies were recovered from the exact artifact; no separate repository-body fetch was added. The reviewer did not execute either archived source file.

## Relation to the separate checker-input comparison

This hosted execution used **`f821b6aec5d23c700cd82c18e23908f4a8f1167e`**. It does not provide an official execution at `45583739b5a48476aafa12295eb4ffdca4394523`.

The eleven hosted checker-input records and the MO341854 statement exactly match the authenticated original accepted manifest. Those twelve relevant records also match the saved thirteen-input comparison at `45583739…`; the thirteenth row concerns the separate MO503885 statement. The runtime pins agree with the authenticated prior dependency manifest. `VERIFIED.json` binds the exact local comparison files used, while preserving the distinction between direct execution and recorded-input equivalence.

## Reproduce the local evidence verification

From the workspace root:

```sh
python3 publication-followthrough/mo341854-current-hosted/verify_recovered_evidence.py
```

This reads saved evidence and the already authenticated sibling comparison records, then writes `VERIFIED.json`. It performs no network access, Git fetch, Lean execution, or official-checker execution. Its 148 checks include individual archive hashes and cross-file identity checks; they are not 148 independent mathematical tests.

No present canonical-main state, PR merge, new target claim or publication-owner transfer is asserted. Canonical publication owner 474 remains responsible. No remote mutation or canonical-repository network read occurred in this review, and no service backoff was observed.
