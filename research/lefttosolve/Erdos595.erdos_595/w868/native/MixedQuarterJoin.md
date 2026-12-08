# Mixed-provenance four-quarter join — draft, not activated

This separate driver preserves the running Q2/Q3 producer checkout and the original
same-run validator. It is **not a verification receipt**. No job is dispatched by
this change.

Q0/Q1 recovery archives are pinned by the successful producing run, job, commit,
artifact ID and independently recorded GitHub ZIP digest. Their original and
repaired manifests remain distinct. Per-module original passing receipts are
checked against the archived original-job receipt digests; rebuilt receipts are
checked against the recovery head, without relabeling. All actual companion
objects must match their per-module strict receipts. A shared module must have
identical sources and all companion digests in every input. A mismatch stops
rather than selecting an arbitrary producer's object.

Q2 and Q3 are still running/queued. Obtain successful job metadata, exact
artifact IDs, GitHub ZIP digests and tarball digests from the corresponding
producer logs, independently of the archives. Commit the resulting two-entry
JSON as a separate immutable input; the required entries each have artifact,
zip_sha256, bundle_sha256, attempt. Do not supply guessed values. If a recovery
is necessary, update the adapter and the pins with the actual additional history
instead of bypassing the second-wave gates.

Review before activation: confirm actual Q0/Q1 ZIP member paths and original audit
schema, GitHub run/job and artifact response fields/names, attempt policy,
all compiler companion inventories, common module byte equality, and the
immutable checkout of the original driver/checker. Run Python syntax checks and
negative preflight tests (wrong ZIP SHA, missing companion, changed shared object,
wrong source/head, missing quarter). The exact final proof generation reuses
the existing half-join and all_cores source generator and ordinary-import probe.
Do not treat the preflight or code review as a kernel pass. Preserve all exact
input manifests, final stdout, final objects and final receipts if the join runs.

The subsequent finite graph bridge, and especially the Erdős 595 infinite
existence theorem, remain separate obligations. No root submission or credit
is justified by this driver.
