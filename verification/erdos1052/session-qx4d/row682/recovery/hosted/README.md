# Existing row682 evidence acquisition

Session: `sess-20261214-0559-qx4d`.

This inert wrapper downloads the original run **49238259127**, attempt **1**, job **151478266150**, at activation `cdcb4f21cbe0a65d0e06c3c783770f45901c3658`. It uses authenticated read-only GitHub GETs for the original run, attempt jobs, artifact inventory, full job log, and the two exact original ZIPs.

The existing reconciler is fetched from immutable commit `e59f07f81b3bfbb7f49e94be13d6246a942676f3`, verified against its 32,564-byte size, SHA256 `c85a566efabb335453e4e4e7de9fda56113226e6d66e62d7c0c0e757a8165c2b` and Git blob `666fc1fe6bf62f574dbacb30df06073e429f058a`, then invoked with its unchanged CLI. No Lean or Git command runs.

| Original ZIP | Artifact ID | Bytes | SHA256 |
| --- | ---: | ---: | --- |
| prepared | 16727593741 | 3562313 | `510c13882b31540400d0d5225685865edb2cdc836f971cec1e07ee4b80e9f25b` |
| complete | 16726909607 | 9533226 | `e2672afab18c28c4c717076a2a5bdd3ae534f22663394740e5487814ffdd6cb2` |

Every metadata identity and both downloaded ZIP byte counts/digests must match before reconciliation. The wrapper preserves raw API bodies, full log, original ZIPs, exact collector source, authenticated source API response, actual collector command/stdout/stderr and all reconciliation outputs. It rehashes the eight original inputs after the collector returns.

`acquisition.json` records provenance, actual command outcome and input bindings. The collector's exact `reconciled/reconciliation.json` is printed unchanged. Both receive byte-count/SHA256 bindings and separate `QX4D_ROW682_ACQUISITION_JSON_BEGIN/END` and `QX4D_ROW682_RECONCILIATION_JSON_BEGIN/END` log markers. Full text exports and native binaries are preserved in the resulting artifact and are not printed again.

Acquisition succeeds only when the unchanged collector exits zero and authenticates the evidence. An authenticated original failed or incomplete proof retains its original failed/incomplete outcome and `native_row_verified: false`. The wrapper never upgrades it to a proof. The existing collector alone establishes a successful exact row; registered H3, root and stock-checker verdicts remain outside scope.

The workflow remains outside `.github/workflows/` until root activation. It grants only `contents: read` and `actions: read`, verifies this wrapper's exact SHA256 before execution, and always uploads the collection directory with `include-hidden-files: true`. Its narrow paths do not touch or trigger the original row proof workflow. Redirects retain the bearer token only at `api.github.com`; external downloads receive no bearer credentials. Retries are bounded and limited to transient GET failures.

Local Python/YAML execution was unavailable during preparation because the executor failed before startup with `bwrap: No space left on device`. The prepared workflow performs the wrapper syntax check before acquisition; independent source review remains required before root activation.
