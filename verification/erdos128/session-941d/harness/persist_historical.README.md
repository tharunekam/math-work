# Dedicated historical ZIP persistence

This writer preserves the fourteen exact historical GPath source/receipt ZIPs (11,812,623 bytes) under `verification/erdos128/session-941d/historical/archives/`. It performs no Lean work and does not download the twelve large object bundles. It imports only the Python standard library.

## Hosted integration

Use one independent `persist-historical` job in the reviewed activation workflow. Give only this job `contents: write` and `actions: read`; the proof jobs retain read-only permissions. Check out the immutable reviewed writer commit into `control` with `persist-credentials: false`, then run:

```yaml
- name: Preserve exact historical ZIPs
  run: python3 -I control/verification/erdos128/session-941d/harness/persist_historical.py --publish
  env:
    GH_TOKEN: ${{ github.token }}
```

The script checks the standard GitHub Actions repository, branch and event context. It needs no other secret or custom input. Omitting `--publish` runs the artifact and collision preflight with no remote writes. The source/spec are immutable inputs for review; the spec is descriptive, while the script hardcodes the exact repository, branch and fourteen paths, artifact IDs, sizes and SHA256 digests.

The writer creates its own shallow sparse native mirror, independently of the pinned `control` checkout. It removes `GH_TOKEN` and `GITHUB_TOKEN` from native Git's environment, uses the public HTTPS remote, and performs a clean `git pull --rebase --no-autostash` before each attempted API ref update. It never runs `git push`. Updates use GraphQL `updateRefs` with the exact `beforeOid` and `force: false`; a peer advance causes reconstruction on the new parent. Every CAS response or transport error is followed by a native readback before a retry.

The fourteen ZIPs are downloaded through authenticated GitHub metadata/API requests, with authorization stripped from every storage redirect. Byte length and SHA256 must match the approved constants. No archive is extracted and no downloaded code is executed. All exact ZIP bytes remain in the writer's memory until their binary Git blobs are created; there is no coupling to the proof reader's object-ZIP deletion.

Existing identical paths are reused without an Actions artifact download. A conflicting file, nonregular entry, conflicting receipt, or nondirectory ancestor aborts. Only missing whitelisted entries are added to the latest tree. The dedicated `archives/SHA256SUMS` and deterministic `archives/persistence.json` leave the prior audit files unchanged. The persistence receipt records exact ZIP Git blob IDs, SHA256 digests, original run/head/plan, and the writer's own source digest. Commit metadata and workflow logs bind a particular execution; the deterministic receipt itself does not change on an identical rerun.

## Focused validation and limits

The included twenty-one offline tests passed against writer SHA256 `aba84f9c62734deec0559596a06160e2b4e62fe99c2634affe63bbef379d4d8a`. They cover missing/partial/complete archives, collision refusal, peer advances before and during CAS, ambiguous success, permission denial, exact GraphQL CAS arguments, redirect token stripping, payload bounds and path confinement. HTTP and native Git are mocked. This does not claim a live native clone/pull or hosted writer run.

Reproduce the offline tests with:

```text
python3 -I verification/erdos128/session-941d/harness/persist_historical_test.py
```

No workflow is activated by these files. A real hosted invocation must retain the declared permissions separation and immutable source binding.

## API provenance

- https://docs.github.com/en/graphql/reference/git#updaterefs documents atomic `beforeOid` checks and optional non-fast-forward updates; this writer sets `force` to false.
- https://docs.github.com/en/rest/git/blobs#create-a-blob documents binary base64 blob creation under Contents write permission.
- https://docs.github.com/en/actions/tutorials/authenticate-with-github_token documents job-specific token permissions.

## Preserved first hosted failure

Run `49229106807`, job `151448566288`, checked out writer source `0b263a98cb5946a238f98ed5d62504503c59d308` and failed while obtaining an artifact download. The exact decoded raw log and failure receipt are retained beside this file. This transport failure occurred in preparation, before Git blob/tree/commit/ref writes, and is not a Lean failure. The original diagnostic omitted the HTTP status, so no precise status is asserted. This correction aligns the authenticated API request with the documented JSON Accept header, retains octet-stream only on signed storage, and adds bounded HTTP status diagnostics without signed URLs or tokens. It does not change artifact pins, publication paths, native pulls, CAS or collision gates.
