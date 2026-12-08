# Direct dispatcher certificates

Each checked base exports a closed Lean theorem for the original `WitegForest.searchMode` at exponent 53. Group 0 uses ordinary mode. Groups 1 and 2 use six-hole mode. The immutable 922-row catalog supplies the expected visit, lower and upper counts. The tracer proposes the witnesses. Lean verifies the concrete donor lists, capacities, terminal catalog, arithmetic branches, complete child lists and induction back to the initial state.

The shared workflow on `swarm/problem-Erdos1052.erdos_1052` runs on changes to its YAML or `request.json`. The published request selects all 922 bases in 64 shards balanced by visit count, with four hosted jobs running concurrently. The workflow accepts the same selection through manual dispatch when GitHub has registered the workflow on the default branch.

Use `bases` for explicit comma-separated values, or `start` and `count` for a zero-based index window in ascending catalog order. A count of zero selects every remaining row. Set `resume_run` to a prior action run on this swarm branch to restore completed artifacts with the same shard layout. Each completed row has a source archive, checker transcript, theorem binding and axiom audit. The runner stages build products in temporary directories. It recognizes checked-in fleet row packets by verifying their source manifest, original core module hashes, exact theorem text, axiom audit and successful independent replay.

For a local run, place the stock Lean 4.33.1 release at commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` on PATH and run the following commands from this directory.

```sh
python3 run_rows.py check --bases 11621,12917 --shards 1 --out receipts
python3 run_rows.py summarize --bases 11621,12917 --artifacts receipts --out summary
```

Rerun the same command against the same output directory to resume. Use `--resume PATH` to reuse a prior artifact directory, or `--no-seeds` on an empty output directory to request independent regeneration of already-checked repository rows. A failed row leaves its error receipt, and the worker proceeds with the other rows in its shard. The summary checks exactly the requested coverage with no duplicate bases. The self-contained source archive for a freshly generated row includes a manifest with the dependency order and SHA-256 of every Lean file.
