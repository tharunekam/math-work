# Read-only row701 artifact reconciliation

Session sess-20261214-0559-qx4d.
Exact run49240969258, attempt1, job151487117967, activation
43648dbf256a431738fafe49ed36ae849677b8b2.
Enabled-request SHA2564625c181bd8aeb230838b9351d7e39e89bf52a5b3ee29aebd9a4c4231382f6ae.

This inert collector performs no network access, Lean execution, Git write,
workflow activation or proof rerun. It is a parameter-only adaptation of the
independently reviewed row682 collector666fc1fe. Reversing exact row/source/
count substitutions restores that entire collector body byte forbyte; the
fixed PINS record is separately checked.

Supply original TERMINAL run/jobs/artifacts API JSON, complete raw job log,
and BOTH actual prepared/complete ZIP files. Artifact names are exactly
e1052-row701-prepared-qx4d-49240969258-1 and
e1052-row701-complete-qx4d-49240969258-1. Actual artifact IDs, sizes and SHA256
come from those same API records and must match independently downloaded bytes.

```bash
python3 -I reconcile.py \
  --run run.json --jobs jobs.json --artifacts artifacts.json \
  --job-log raw-job.log --prepared-zip prepared.zip --complete-zip complete.zip \
  --output fresh-reconciliation
```

Every original ZIP member is independently hashed. Both ROW701 prepared/
complete export envelopes, compressed/raw payload hashes, chunk sequence,
base64 file bodies and archived envelopes must agree. Hidden executed-workflow
provenance must actually exist, as required by include-hidden-files:true.

The success path checks the exact source graph, original3literal types,
unchanged accepted verifier and all helper/runtime/control bindings, full
terminal([],0),794encoded action diagnostic, S between25and32,
S+6modules/S+23standard-only named axiom reports/2*S+15complete proof commands.
Strict native flags, all raw streams, fresh project separation, before/after
source inventories, every actual project native body (.ir.sig included) and
original artifact/API identity are checked.

Authenticated text, API records and raw job log are retained. An authenticated
failed run remains native_row_verified=false with its actual failed command
prefix. Metadata success or exit0 from evidence authentication is insufficient:
require authentication_status=passed, native_row_verified=true, and
proof_outcome=PROVED_EXACT_ROW_701.

The original SDK executable/shared-library/Init bodies are outside these
evidence ZIPs. The collector preserves the pinned producer's archive/body
authentication and complete runtime manifest, including Init .ir.sig entries,
but explicitly does not claim independently hashing/replaying SDK bodies.
All actual project native bodies ARE independently hashed from actual ZIPs.

Actual local Python AST/import/immutable-pin checks passed. The protocol logic
is identical to the independently reviewed row682 collector, whose synthetic
failure/transport tests passed. No actual row701 ZIP reconciliation or Lean
execution was performed by this collector at commit time. Root may run it in
an independently reviewed read-only hosted acquisition step when the original
proof run is terminal; no second proof gate is needed.

This can establish only original finite row701. FullH3/root/stock/publication
claims remain false ornull.
