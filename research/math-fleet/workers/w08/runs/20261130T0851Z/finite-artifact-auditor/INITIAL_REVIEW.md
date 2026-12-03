# Independent static review of the finite artifact auditor

Reviewed SHA256: `40e7e70fe5a14154413f1255a5d99793b1f15a574826d5dada89537bd360c1b0` (17,027 bytes).

**Verdict: two narrow integrity fixes required before relying on its success record.** This review is static only. No auditor execution, synthetic artifact suite, Lean run or remote call was performed.

## Material findings

1. **The authenticated ZIP bytes are not the bytes opened for parsing.** The script reads `archive = args.zip.read_bytes()` and verifies that value's size/digest, then opens `zipfile.ZipFile(args.zip)` from the path again. Replacing the path between those operations lets the parsed payload differ from the authenticated archive while the success record retains the first value's digest. Open `zipfile.ZipFile(io.BytesIO(archive))` instead. The expected-input JSON has the analogous record-only mismatch: it is parsed from an initial read but its reported SHA256 is computed by reopening the path at the end. Retain and hash its original raw bytes.

2. **Output ownership is not exclusive.** Checking that the output is absent or empty, then calling `mkdir(..., exist_ok=True)`, lets two concurrent audits pass the check and write into the same directory. Their payloads and final `AUDIT.json` can be interleaved. Require a new output directory and atomically claim it with `mkdir(..., exist_ok=False)` after all input checks. No test framework is needed for either repair.

## Checks that passed static inspection

The fixed two-target scope, separate S/W roles, run/job/attempt/artifact binding, authenticated archive digest and size, request/source SHA256 and Git blobs, literal target guard, exact compiled submission, strict actual exits and allowed transitive axioms are otherwise consistent with the accepted A343387 evidence layout. The frozen checker/logger/verifier, catalog, manifest, compiler commit and all nine dependency revisions are checked.

Required archive members match the accepted layout, with `elan-init.sh` deliberately optional for a cache hit and pinned by hash when present. No fixed overall member count is assumed. The original cached authenticated A343387 `/runs/<id>/jobs` response actually includes `run_attempt: 1`, so requiring that observed job field is supported; the script does not incorrectly require an artifact `workflow_run.run_attempt` field.

ZIP names and duplicates are checked, symlinks and special member types rejected, checksum coverage is complete, JSON duplicate keys are rejected, and no payload code is executed. It uses manual writes after evidence checks rather than `extractall`.

## Authentication boundary

The README correctly states that the script cannot authenticate caller-supplied metadata itself. The controller must obtain the expected run/job/artifact observations through its authenticated GitHub connector, and must supply the independently reviewed proof/request and driver/workflow identities. Null, pending, absent or unsuccessful observations do not pass the current conditions. This review does not certify fabricated metadata or establish any pending run's success.
