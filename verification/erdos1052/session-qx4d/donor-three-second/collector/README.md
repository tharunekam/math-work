# Final donor artifact authentication

Session: `sess-20261214-0559-qx4d`.

This packet authenticates one completed donor research gate from its original GitHub API metadata, full job log, source controls, and artifact ZIP. It does not run Lean, replay any kernel, change proof sources, or assert an upstream stock-checker verdict.

## Pending bindings

`pins.template.json` is deliberately not executable while its state is pending. The earlier donor runs remain failed. Before use, bind the exact final successful run/job/attempt/activation, request/driver/workflow bytes and Git blobs, and terminal artifact ID/size/SHA256; set state to `READY` and save the reviewed file as `pins.json`. A placeholder or incomplete binding fails before any network request.

The prepared workflow is inert outside `.github/workflows/`. Root owns activation and shared state. No permission elevation, proof rerun, or synthetic acceptance is part of this packet.

## Local collection

Python 3.11 or later and its standard library suffice. Supply original files in one input directory:

- `run.json`, `job.json`, `artifacts.json`: unwrapped original GitHub API bodies.
- `job.log`: full original timestamped job log.
- `artifact.zip`: untouched downloaded artifact.
- `request.json`, `verify.py`, `workflow.yml`: exact source files at the pinned activation.

```bash
python3 collect.py --pins pins.json --input-dir original-inputs \
  --output-dir authenticated --no-log-export
```

Local mode makes no network calls. Its report explicitly records caller-provided metadata provenance. Preserve the authenticated API/download provenance alongside those inputs. In a transient executor, all download, verification, export retrieval and Git persistence must happen within one surviving process/session.

Omitting `--input-dir` uses read-only authenticated GitHub GETs with `GITHUB_TOKEN` and `GITHUB_REPOSITORY=tharunekam/math-work`. Retries are bounded and limited to transient GET failures. Bearer credentials are not forwarded to external download origins, and signed redirect URLs are not recorded. The hosted fallback grants only `contents: read` and `actions: read`.

## What is checked

The request, driver, and workflow must exactly match their byte counts, SHA256 values and Git blobs. The driver's frozen request is parsed as JSON without executing driver code. API run/job/artifact identities, successful statuses, exact source activation, and API ZIP digest/size must match the final pins.

The complete receipt and both audit streams are reconstructed from full job-log markers and checked against their byte bindings. Separately printed real command records must equal the receipt. The artifact must contain those exact same bytes.

A complete successful gate has 108 commands: 47 Git identity checks before, 47 after, and 14 substantive commands. All 216 actual stdout/stderr bodies are rehashed against their recorded identities. Commands, working directories and import environments must match the original protocol; every command must exit zero without timeout, interruption or exception. Command limits may be shortened by the original aggregate deadline, but cannot exceed their original limits.

The four target modules are checked over genuine imports, with `leanchecker -v MODULE` and no `--fresh` claim. Strict compiler flags and the canonical staging/build commands are preserved. The unchanged literal audit source must match its exact pinned bytes, and the eight named axiom reports must contain only the original allowed axioms.

The collector verifies the 17 original input/control files, exact five staged Lean sources, original and staged lakefiles, every genuine staged canonical source, and before/after repository/package/runtime identities. Every ZIP member is hashed. Every native tar member body is streamed and checked against the full original object inventory; there is no hardcoded canonical object count. Missing, extra, duplicate, unsafe or nonregular members fail authentication.

The actual donor upload omitted the hidden active workflow member `donor-three-second-qx4d/input-sources/evidence/.github/workflows/e1052-donor-three-second-qx4d.yml`. Only that exact omission is permitted: the separately supplied activation workflow must match its pinned bytes and Git blob, the original receipt's file binding, and the byte-identical archived `prepared-workflow.yml`. The report identifies this source as external pinned Git evidence, records the omitted member explicitly, and counts only present input sources as archived. Every other missing member still fails authentication. If the active workflow is present in a future copy of the original layout, its actual ZIP bytes are checked normally.

Runtime executable bodies are not inside the gate artifact and are not independently rehashed by this collector. Their evidence remains the original official release archive pin and the driver's matching before/after executable/shared-library identities; this limitation is explicit in the output.

## Durable outputs

`artifact-verification.json` contains every archived source, staged source, canonical source, ZIP member and native object identity, plus the actual verification scope. The exact `receipt.json`, `request.json`, and 28 substantive command stdout/stderr streams are preserved as files. All other command streams are authenticated and retained in the original artifact; no claimed stream is synthesized or reconstructed.

`export.json` packages those 31 files as byte-count/SHA256-bound base64 chunks. Join each entry's `chunks` in order before decoding; each chunk is at most 16,384 characters, including for large receipts. Empty real streams have one empty chunk. Canonical source bodies, the large catalogue, and native binaries are not exported in the log payload.

Without `--no-log-export`, the payload appears between `QX4D_DONOR_EXPORT_JSON_BEGIN` and `QX4D_DONOR_EXPORT_JSON_END`, preceded by `QX4D_DONOR_EXPORT_BINDING`. The collection report is independently byte-bound between `QX4D_DONOR_COLLECTION_JSON_BEGIN` and `QX4D_DONOR_COLLECTION_JSON_END`.

Exit zero requires complete successful authentication. Failure retains downloaded inputs, available original receipt/audit bytes, and a readable collection error; it never creates a successful export. The exact donor slice remains research support, and the full donor/root theorem is outside this gate.
