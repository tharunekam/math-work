# MO264127 H1 - read-only reconciliation collector

## Established status

Official Left to Solve acceptance is recorded for `mo-264127.R1.H1`, canonical PR #110919, author `i-kacba`. The official status API snapshot (`asOf` 2026-12-02T16:33:35.715Z) records acceptance at 09:09:24Z. Prior authenticated GitHub verification recorded merge at 09:11:57Z into `94e219868988483c2a3e728c499daf080e916f59`. The working-fork PR #139 and its checker run are distinct. The included earlier receipts are preserved byte for byte.

H1 is an intermediate step covering all nine ODE comparisons for degrees 6 and 7 at all nonnegative real times. Neither the degree-at-least-8 H2 step nor the original graph problem is established by this acceptance.

## Remaining evidence

Collect the actual canonical main proof bytes pinned to a captured main SHA; inspect the current heads, changed paths, comments, exact-head checks and available official run artifacts for #110919, #111346, #112039; obtain the live catalog detail; fetch exact CONTROL bytes and original operating protocol, and inspect the H1 and w04 entries and historical run evidence. Record whether the old worker lifecycle has been superseded. Never reuse the expired generation 8 / target generation 2 tokens or apply the old finish proposal. Do not acquire H1 or w04, submit another proof, change another contributor's PR, or disturb later Shallit work.

## Use in the original authenticated workspace

Requires Python 3.10+ and an already authenticated GitHub CLI (`gh`); no third-party Python packages. No Lean installation is required for evidence collection. Do not extract or pass GitHub tokens. Before invoking, check the actual latest fleet service hold and any server Retry-After; set `FLEET_RETRY_UTC` to the actual authorized earliest read time, including its timezone. Do not run during a newer hold.

```sh
python3 -m unittest -v test_reconcile_h1.py
python3 reconcile_h1.py --not-before "$FLEET_RETRY_UTC" --out h1-evidence
```

For a bounded separate phase use `--phase proof`, `--phase registry`, `--phase prs`, or `--phase catalog` with a new output directory. Do not run phases in parallel to circumvent a failure. The collector spaces requests, stops GitHub reads on the first 429/403/5xx or unexpected transport failure, records returned Retry-After if exposed, and never retries automatically. It uses only GitHub GET calls and documented independent Left to Solve status endpoints. It never changes any remote ref, PR, lease, automation, or registry. Raw responses, exact decoded file bytes, selected checker artifact ZIPs and a SHA-256 manifest are stored locally. Workflow/artifact pagination and extraction are bounded; inaccessible, expired or truncated artifacts are not equivalent to a verified verdict.

## Verification caveats

The collector records candidate official workflow artifacts and exact registry records. A human or the original authorized coordinator must interpret the actual pinned checker rules and registry schema. An artifact is not a raw accepted verdict unless it is traceably the official verdict for the exact submission head, proof path and permissible axiom set. The collector deliberately does not set the `complete` field to true or make any registry edits. It cannot certify closure of missing evidence by inference. The current ChatGPT environment did not have `gh`, the original workspace, Lean, or live canonical proof/CONTROL bytes. Live execution of this collector has not been performed. Its nine offline tests use synthetic fixtures, not actual upstream receipts.

## Files

- `reconcile_h1.py`: standard-library read-only evidence collector.
- `test_reconcile_h1.py`, `TESTS.txt`: nine passing synthetic/offline tests.
- Two immutable prior JSON receipts: separately established acceptance and incomplete reconciliation.
- `SHA256SUMS.json`: integrity manifest for this kit, not proof of upstream acceptance by itself.
