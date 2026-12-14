# Existing row701 evidence acquisition

Session: `sess-20261214-0559-qx4d`.

This inert wrapper downloads the original run **49240969258**, attempt **1**, job **151487117967**, at activation `43648dbf256a431738fafe49ed36ae849677b8b2`. It uses authenticated read-only GitHub GETs for the original run, attempt jobs, artifact inventory, full job log, and the two exact original ZIPs.

The existing reconciler is fetched from immutable commit `eb68ff81a93d8c8bfe0e28ab5b5779099a520014`, verified against its 32,561-byte size, SHA256 `f466a9ae8141aab20d10be30921e78e21351dda46b31a36a83e10b94db55e492` and Git blob `2ea491d55ef48099a3185aa66d4f2878158f72de`, then invoked with its unchanged CLI. No Lean or Git command runs.

| Original ZIP | Artifact ID | Bytes | SHA256 |
| --- | ---: | ---: | --- |
| prepared | 16729860223 | 3569111 | `433aea05c7141a56e886623ce6b293405718e17f826990ad27012d20267cb8e2` |
| complete | 16728708100 | 9684344 | `6b4e6aebde6977f5ec40f65687c6fc7b02bd0ba3c4bf9681439e0719ce951b4b` |

Every metadata identity and both downloaded ZIP byte counts/digests must match before reconciliation. The wrapper preserves raw API bodies, full log, original ZIPs, exact collector source, authenticated source API response, actual collector command/stdout/stderr and all reconciliation outputs. It rehashes the eight original inputs after the collector returns.

`acquisition.json` records provenance, actual command outcome and input bindings. The collector's exact `reconciled/reconciliation.json` is printed unchanged. Both receive byte-count/SHA256 bindings and separate `QX4D_ROW701_ACQUISITION_JSON_BEGIN/END` and `QX4D_ROW701_RECONCILIATION_JSON_BEGIN/END` log markers. Full text exports and native binaries are preserved in the resulting artifact and are not printed again.

Acquisition succeeds only when the unchanged collector exits zero and authenticates the evidence. An authenticated original failed or incomplete proof retains its original failed/incomplete outcome and `native_row_verified: false`. The wrapper never upgrades it to a proof. The existing collector alone establishes a successful exact row; registered H3, root and stock-checker verdicts remain outside scope.

The workflow remains outside `.github/workflows/` until root activation. It grants only `contents: read` and `actions: read`, verifies this wrapper's exact SHA256 before execution, and always uploads the collection directory with `include-hidden-files: true`. Its narrow paths do not touch or trigger the original row proof workflow. Redirects retain the bearer token only at `api.github.com`; external downloads receive no bearer credentials. Retries are bounded and limited to transient GET failures.

Local Python/YAML execution was unavailable during preparation because the executor failed before startup with `bwrap: No space left on device`. The prepared workflow performs the wrapper syntax check before acquisition; independent source review remains required before root activation.
