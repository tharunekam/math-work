# E601 b239 hosted receipt authenticator

This is a pending acceptance gate for source candidate `df01ae97c719bb50a537574cd864fbdf64811937`, parent `5ccabd17786ad904144c19c607da8bed003b0b14`. Preparing these files does not establish Lean acceptance.

`prepare-expected.py` reads existing native Git objects and independently reconstructs all 195 source bindings, the exact seven-file candidate diff, the 45 requested roots, and the unchanged checker/compiler pins. It writes `expected.json` once. It performs no network access and no Lean execution. The hosted job body must match the original candidate workflow except for the fixed candidate selection, source-workflow sparse-checkout entry, read-only evidence copies, checker hash enforcement, and artifact naming.

The completed run must be bound before the verifier can accept anything. Fill the exact harness commit, run ID/attempt, job ID, artifact ID, artifact SHA256 and byte length only from independently observed official GitHub metadata. For `metadata_observations`, record the official API URL, UTC observation timestamp, and canonical JSON SHA256 of the selected run/job/artifact object. Canonical JSON means UTF-8 JSON with sorted keys, separators `,` and `:`, and `ensure_ascii=False`. Set `status` to `BOUND_COMPLETED_RUN` only after those observations show the exact successful run and job. Verify the native harness workflow blob against `hosted_workflow` before binding its commit.

Run the sole full-graph acceptance check with:

```bash
python /workspace/scratch/05b17b982b75/audit2330/e601-b239/verification/authenticate-hosted-e601.py \
  ARTIFACT.zip RUN.json JOBS.json ARTIFACT.json RECEIPT.json
```

Metadata may contain a single artifact/job object or the official list response containing it. The expected metadata fingerprints apply to the selected object. No downloaded source or checker is executed by the authenticator. Unbound inputs produce `PENDING` and exit 2; inconsistent, missing, failed or blocked inputs produce `REJECTED` and exit 1. Only the exact complete result produces `ACCEPTED_HOSTED_STRICT_COMPILATION` and exit 0.

The ZIP is read without extracting files. Every member is CRC checked; duplicate names, unsafe paths, encryption, symlinks, special files, unexpected/missing members, and excessive expansion are rejected. The exact successful packet has 598 regular files: 195 source files, 195 module reports, 195 module logs, and 13 auxiliary input/provenance/log files. Every source is checked by SHA256, Git blob ID and byte length. The raw candidate commit must hash to the expected commit and contain the expected parent and tree.

Every one of the 195 modules must report `accepted: true`, exit 0, the exact strict compiler command, the expected source digest and imports, a log whose hash matches, complete expected axiom audits with only `propext`, `Classical.choice`, and `Quot.sound`, and a compiler-reported object hash and length. Missing, failed or blocked modules are rejected. The archived sources must reconstruct an acyclic graph covering all 195 modules from the exact 45 audited roots.

The receipt distinguishes raw source authentication from compiler-reported object information. Compiled object bytes are not archived, and this job does not run a separate `leanchecker` replay. Formal Conjectures, Mathlib and compiler pins are supported by the fixed workflow and successful prerequisite steps; their complete installed trees are not included in the receipt. Original W852, TheWaler and previous session 6ed6 credit is preserved.
