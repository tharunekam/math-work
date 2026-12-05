# Recover an interrupted filing shard

Use the original workflow commit and its producer, cohort, canonical reference, and manifest digest. Download the original attempt's pinned membership and the archived shard files. Preserve original artifacts. Place the nine unaffected shard files once each in a new aggregate receipt directory. For each affected shard, supply its downloaded JSONL file and SHA256 to the recovery entrypoint.

```bash
p=research/math-fleet/workers/w67/preflight/parallel
source_shard=prior/shard-8.jsonl
python3 -I "$p/recover_shard.py" \
  --request "$p/shard-request.json" --membership pinned-membership --sha256 "$MANIFEST_SHA256" \
  --scope "$p/cohort.json" --scope-sha256 "$SCOPE_SHA256" --helper "$p/../pr_paths.py" \
  --shards 10 --index 8 --prior "$source_shard" --prior-sha256 "$(sha256sum "$source_shard" | cut -d' ' -f1)" \
  --minutes 80 --out recovered-8
cp recovered-8/shard-8.jsonl combined-receipts/
python3 -I "$p/census.py" aggregate \
  --request "$p/shard-request.json" --membership pinned-membership --sha256 "$MANIFEST_SHA256" \
  --scope "$p/cohort.json" --scope-sha256 "$SCOPE_SHA256" --helper "$p/../pr_paths.py" \
  --shards 10 --receipts combined-receipts --out restored-aggregate
```

Replace 8 with the affected partition index. If the original artifact is missing, omit both prior arguments to inspect that partition’s full original membership. A completed source triggers zero PR/head checks. Keep the same immutable pairs for earlier and later heads of one PR. Only use files from the pinned original Actions run and attempt or its recorded recovery. The checksum argument verifies local source bytes and the receipt header independently binds the producer, canonical commit, cohort, membership, and partition.

Each recovery output includes the exact rescan pair list, its digest, the reused and newly verified counts, and remaining gaps. A malformed interior row or wrong header rejects that source. A truncated final row, duplicate pair, invalid row hash, or unresolved row cannot contribute a completed result. The ordinary aggregate verifies the reconstructed ten-part union. Use its output with the original tail verifier to cover activity through a fresh cutoff.
