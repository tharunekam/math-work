# Finite-leaf actual artifact audit

The auditor is limited to oeis-a352632.R1.H1 and oeis-a343411.R1.H1. It replays the evidence checks from the accepted A343387 artifact audit with fixed checker/verifier/runtime pins. It does not fetch GitHub, run Lean, update CONTROL, or infer a successful run from a queued request.

Copy EXPECTED.template.json and fill every null field from the exact reviewed source/request identities and authenticated GitHub run, job, and artifact observations. The script cannot independently authenticate caller-supplied metadata: obtain it through the controller's GitHub connector. Do not convert pending or unavailable observations into expected success values.

Run only when the actual completed archive and metadata exist:

    python3 finite_runtime_audit/verify_artifact.py \
      --expected /absolute/path/expected.json \
      --zip /absolute/path/artifact.zip \
      --proof /absolute/path/frozen-proof.lean \
      --request /absolute/path/frozen-request.json \
      --out /absolute/path/new-audit-directory

The output directory must not exist. After all evidence checks pass, an atomic directory creation claims it; an existing directory is rejected, including an empty one. The ZIP is parsed from the same in-memory bytes whose authenticated digest was checked. All checks finish before any extracted evidence or success record is written. On success it saves the original archive payloads under hosted/ and writes AUDIT.json. On failure it exits nonzero without an AUDIT.json success record. These outputs report observation of an existing official run, not a new Lean run or catalog PR acceptance.

Required metadata includes completed successful run and job identities, event workflow head W, run attempt, artifact ID/name, exact compressed size, sha256-prefixed archive digest, nonexpired status, and artifact workflow-run binding. Source S remains separate from W. The caller also supplies the exact proof/request SHA-256 and Git blobs, verification key, and independently reviewed driver/workflow SHA-256 values. The output records the hash of the initially read expected JSON bytes.

Checks cover ZIP CRC and unique safe paths; complete original SHA256SUMS; byte-identical frozen proof/request; mapped reduction; fixed checker/verifier hashes and catalog/FC manifest; all nine dependency revisions and Lean 4.33.1 full commit; four actual zero exits; literal official source/guard/audit bytes; and exactly one actual theorem-axiom report with no sorryAx or disallowed axiom. The axiom set must match the actual axiom and result JSON records.

There is no hardcoded total file count. A cache-hit artifact may omit elan-init.sh; if present, its frozen SHA-256 must match. The forwarding logger's frozen hash is always checked.

Preparation status: code and an intentionally incomplete metadata template only. No archive audit, Lean run, remote request, or verdict generation has been performed by this preparation task.
