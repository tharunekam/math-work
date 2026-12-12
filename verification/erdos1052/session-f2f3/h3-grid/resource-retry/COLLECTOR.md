# Authenticating the bounded pilot

`collect.py` is a separate derivative of the original ced9 collector. The
original collector remains unchanged. This reader never downloads files or
executes Lean; it checks already materialized evidence against independently
supplied GitHub API metadata and immutable run identifiers.

Required inputs are the original GitHub artifact ZIP, the API artifact-list
response that includes its digest, its exact artifact ID, expected run ID,
attempt, and launch/harness commit, plus the unchanged original request and
source checkout. The expected artifact name is
`h3-retry-f2f3-<run>-<attempt>-b0`. The ZIP must contain only
`block-0.tar.gz`.

Example command shape; replace the four uppercase identifier placeholders
with the actual independently observed values:

```sh
python3 -I verification/erdos1052/session-f2f3/h3-grid/resource-retry/collect.py \
  --request verification/erdos1052/session-f2f3/h3-grid/resource-retry/request.json \
  --input verification/erdos1052/session-f2f3/h3-grid/local-inputs \
  --api-metadata PATH_TO_API_ARTIFACTS_JSON \
  --artifact-id ARTIFACT_ID \
  --zip PATH_TO_ORIGINAL_ARTIFACT_ZIP \
  --expected-run-id RUN_ID \
  --expected-attempt ATTEMPT \
  --expected-harness-commit LAUNCH_COMMIT \
  --out PATH_TO_AUTHENTICATION_JSON
```

The local retry inputs must still be the frozen activated version that
produced the artifact. The reader verifies the API ZIP digest and size;
run/repository/branch/head identity; every tar member hash; original full
source/manifest; retry driver, selection, launch, installer, and old failure
archive; host resource facts; and the exact resource policy. It then repeats
the original collector's source/dependency/native-object checks, strict
compiler and kernel-command checks, exact packed-test guard reconstruction,
and named approved-axiom checks. It requires both selected source modules and
their native replays, then the generated guard and its native replay.

A failed or partial row stays failed. `complete_for_requested_scope` can only
mean successful authentication of index **539**. The report always keeps
`whole_H3_proved: false` and `stock_verdict: null`. No local-smoke bypass is
available. The preserved old ced9 artifact cannot pass as a retry artifact.

`preflight/collector-receipt.json` records syntax/interface preservation and
the negative old-artifact case. It explicitly records that no real retry
receipt has yet been authenticated and no proof was executed during preflight.
