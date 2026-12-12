# Fixed-resource batch for the 314 remaining original H3 tests

This packet is initially inert: `launch.json` has `enabled: false`. Parent session `sess-20261211-2242-f2f3` owns activation under claim `63b096af820efd0eb963ec43249227a6db77014e`. It changes no original Lean source, certificate, theorem, or assembly. Original ced9 source and mathematical credit remain intact.

## Exact scope and provenance

The original full run `48903108619` authenticated 527 of the requested 842 exact original tests and recorded 315 compile RSS failures. The separately authenticated fixed-resource pilot `48907973986` then proved original packet row 539. This batch selects exactly the other **314 recorded failures**, excluding all 528 previously authenticated packet rows.

The source commit is `61fa3e91347285df3e135ed9ecc204f34b9a0f56`; its full manifest SHA256 is `bc584fd8dc3db0839f6f8ecc4d51be070a49ba76937fe02f266e5df9d8b61a04`. Original full-run evidence is published at `a34f20bdc92c7c5e630dbae0ded00a4eb3328966`, and pilot evidence is published at `d49a206f95f31e0a214eea7af302b6a9eb2bb75b`.

Eight exact report/manifest files are copied under `evidence/`. `evidence-pins.json` binds each copy to its immutable commit, repository path, Git blob ID, byte count and SHA256. The producer verifies these raw-byte identities, the published claim, the original accepted/failed partition, the successful pilot, every selected original failure command, all literal certificates and exact theorem/source-module identities. `preflight/git-provenance-receipt.json` independently records direct Git-tree and Git-show equality for every copied input. The 96 original full-run raw archives remain preserved at their published commit; jobs do not duplicate them.

Every plan and shard still runs the successful pilot's **unchanged complete source validator over all 842 original rows**, including all module bytes, Git commit membership, imports, forbidden constructs, source tables, literal certificates, and original positions.

## Fixed execution policy

| Setting | Value |
| --- | ---: |
| Lean heap argument | 5000 MiB |
| Sampled RSS limit | 5500 MiB |
| RSS sampling interval | 0.05 seconds |
| Lean threads | 1 |
| Maximum command time | 300 seconds |
| Per-shard proof budget | 2700 seconds |
| Required additional measured host headroom | 512 MiB |
| Shards | 24 |
| Maximum parallel jobs | 12 |
| Rows per shard | 13 or 14 |
| Checkpoints per shard | 2, containing 10 then 3 or 4 rows |

Sorted selected packet indices are distributed by position modulo 24, balancing row count and the packet's certificate-length ordering. The same successful pilot host/cgroup gate runs before any proof process. There is no resource escalation or fallback. A long row may remain a heap, RSS, time, or proof failure; its actual result is retained.

## Unchanged proof checks

The producer is derived from successful pilot driver SHA256 `e529027bb57b02a37cd39a41c32019fde66e43444afce0ca92692083ee7362fa`; the collector derives from successful pilot collector SHA256 `211832171c1be7e04ebc56f055b6523fa264af6baee174a1549926e66e516601`.

The full source validator, process limiter, host capacity reader, module compilation and independent kernel replay, exact original Boolean-test guard, named axiom audit, guard kernel replay, and shard completion gate remain unchanged. `preflight.py` compares their ASTs directly against those pinned pilot files. The collector's command, recursive module, row type/axiom/kernel verification and raw host-capacity derivation also remain identical. Only selection, published-evidence provenance, sharding, and multi-checkpoint collection change.

`preflight/receipt.json` records the successful inert configure and full-source plan, exact disjoint 314-row assignment, disabled-host rejection, rejection of old pilot artifacts as batch evidence, and unchanged proof-gate comparisons. No Lean proof was executed during this preflight.

## Activation and evidence

The new workflow is `.github/workflows/erdos1052-h3-batch-f2f3.yml`. Its only activation input is this packet's `launch.json`; publication leaves it disabled. The parent activates only after independent review, using a distinct commit. The frozen `resource-retry` packet and original ced9 workflow are untouched.

Each shard publishes two raw checkpoint ZIPs named `h3-batch-f2f3-<run>-<attempt>-s<shard>-b<block>`, plus diagnostics. Retain each **original GitHub ZIP** as `<artifact-id>.zip` and preserve the API artifact listing. The independent collector validates the API digest and length, run/repository/branch/head identity, single expected ZIP member, every tar member, the copied inputs, source/claim/resource bindings, exact cumulative state, native object and command receipts, and all original proof checks.

From a checkout containing the activated batch files, use an exact source checkout as `PINNED_INPUT` and original ZIP directory as `ZIP_DIRECTORY`:

```sh
python3 -I verification/erdos1052/session-f2f3/h3-grid/resource-batch/collect.py \
  --request verification/erdos1052/session-f2f3/h3-grid/resource-batch/request.json \
  --input "$PINNED_INPUT" \
  --api-metadata "$API_METADATA" \
  --zip-directory "$ZIP_DIRECTORY" \
  --expected-run-id "$RUN_ID" \
  --expected-attempt "$RUN_ATTEMPT" \
  --expected-harness-commit "$ACTIVATION_COMMIT" \
  --out "$COLLECTION_JSON"
```

The collector accepts partial downloaded coverage only as partial evidence. Missing checkpoints or unaccepted rows remain explicit failures and force exit code 1. It exits 0 for this batch scope only when all 48 checkpoints are present and all 314 exact selected tests authenticate. It never reports a whole-H3 proof or stock-checker verdict. Parent assembly and exact stock submission remain separate work.
