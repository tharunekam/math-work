# Independent E107 prototype artifact auditor

This auditor authenticates the recorded execution of **run 48918473359, attempt 1, job 150451383835**, at immutable math-work head `c5ebfd9ef12852631f1f28a64358ab20240c2762`. It does not run Lean and does not authenticate the later full 52-file packet.

## Required independent inputs

Retrieve these directly from GitHub after the run finishes, and save the actual API JSON objects in one metadata directory:

- `run-final.json`: run 48918473359, including repository, event, exact head, attempt, workflow 450618276, branch, status and conclusion.
- `jobs-final.json`: the final jobs response containing the `jobs` array and actual `canonical-stock-and-native` job 150451383835 with its step results.
- `artifact.json`: the individual artifact whose name is `e107-canonical-l8f5-48918473359-1`, including its actual ID, byte count, SHA256 digest, expiration flag and workflow-run origin.

Do not obtain these independent metadata files from the archive being authenticated. The expected artifact ID and digest are deliberately not invented before GitHub creates them. Inspect the advertised compressed size against available disk before downloading. The auditor reads the ZIP directly and streams source/object hashes; it never extracts native objects or large catalogs.

The accompanying `source-check.py`, `source-request.json`, and `source-workflow.yml` were fetched independently from the exact launched Git commit. `formal-lakefile.toml` was fetched from the genuine pinned Formal Conjectures commit 9097e2f9. Their Git blobs, byte counts and SHA256 values are recorded in `source-readbacks.json`; the auditor independently pins those exact hashes.

## Invocation

```bash
python3 -I audit_artifact.py /absolute/path/to/actual-artifact.zip \
  --metadata /absolute/path/to/final-api-metadata \
  --sources /absolute/path/to/e107-canonical-l8f5/result-audit \
  --report /absolute/path/to/independent-audit.json \
  --text-output /absolute/path/to/authenticated-text
```

Exit 0 means every complete acceptance condition passed. Exit 2 means the external archive was authenticated but its driver reports incomplete verification; acceptance remains false. Exit 1 means complete acceptance could not be authenticated, including missing metadata, missing manifests or any integrity/schema/command mismatch. An Actions success conclusion alone is never sufficient.

## Acceptance boundary

The audit independently checks the actual run/job/head/attempt/artifact relationship and the ZIP's byte count and SHA256. It rejects duplicate, unsafe or symlinked archive members and requires the result's checksum inventory to cover every actual result payload.

It then binds the actual executed driver/request/workflow, all 104 original tool/catalog/ancestor inputs, their before/after identities, exact three candidate sources, official compiler/Lake/leanchecker identities, locked packages, and the unmodified toolchain. The only permitted lakefile change is the exact OMAReductions library append made by the unchanged stock checker.

All three real stock commands and original accepted verdicts must match their precise source, target, theorem, imports, hypothesis count, statement guard, nonce and recursive-axiom policy. Every retained genuine ancestor/root/child object and actual `.olean` companion is rehashed from the ZIP.

All four strict compiler/kernel pairs must have the exact reviewed arguments, contexts, wrappers, zero exits, genuine measured resource records and matching raw stdout/stderr. Their original source bytes, actual object sidecars and direct imported object identities must match. The generated audit is independently reconstructed byte-for-byte, so its three complete type examples cannot be substituted. Seven source-position-bound `#check` results and seven recursive axiom reports must name the exact public declarations and use only propext, Classical.choice and Quot.sound.

The result explicitly keeps `root_problem_proved=false` and `all_990_canonical_leaves_proved=false`. This prototype tests the canonical root interface, meaningful singleton 21/rest child, and original sample 21 trace leaf. It does not establish all canonical leaves, grant publication priority, or claim an upstream merge.

## Retained evidence

The auditor writes its complete report, compact raw checker/native stdout/stderr/resources, actual command receipts, original stock verdicts, runtime records, immutable control sources, setup text and a compressed complete result-member identity inventory. Native objects and large source inputs remain in the independently bound ZIP and are read as streams.

The unchanged stock checker retains only the last 6000 characters of its inner Lean log in each verdict and deletes its temporary submission/inner stderr. The audit preserves the exact original verdict and complete outer streams, and keeps this limitation explicit. Independent kernel claims are made only for the actual separately recorded `leanchecker` executions, never for a stock command that did not run that executable.

Current status: auditor source/CLI checks only; no actual artifact acceptance is claimed until the final metadata and ZIP pass.
