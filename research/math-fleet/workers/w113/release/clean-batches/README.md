# Verify a published W113 fork batch

After a part’s prerequisites land in upstream main and its clean one-parent commit is published in the fork, add its marker in `research/math-fleet/workers/w113/release/clean-batches/requests/part-NNN.json`. The marker uses the branch name and exact targets in the immutable 654-file plan. The original registration consists of a Git-pinned index and its adjacent filename `part-NNN.tar.xz`. It retains the sources and the original GitHub verdict ZIPs. The upstream signed intake queue is independent of this kernel check.

For part-002 the original index and packet already have these values. Replace both placeholders with the actual Git SHAs only after the fork branch exists.

```json
{
  "schema": 1,
  "part": "part-002",
  "fork": "tharunekam/open-math-agents",
  "branch": "batch/erdos128-vega13-light-part-002-74156ba01bd3",
  "fork_commit": "<published one-parent commit SHA>",
  "fork_parent": "<its upstream main parent SHA>",
  "plan_commit": "509ee75afc661d35683ea84609a34730c63906fc",
  "registration_commit": "ff7880f0e8bb40f0382e01675fa9de77b3ecf2b9",
  "registration_index": "research/math-fleet/workers/w113/release/early-dependency/part-002-index.json",
  "index_sha256": "06cfcb053b70d38314ffab3b05620a73bd188bd554c0033fe93749c2c54e8781",
  "packet_sha256": "6109a59a6f11a678521fa98fdebfed84adda5c8cbf6d9e903b6f80be67269f25"
}
```

The push workflow reads newly added markers. Its first job verifies the exact fork branch, its sole parent, upstream ancestry, all prerequisite hashes, the complete added-file delta, the checked-in sources, and the original evidence. The published commit must carry its sole upstream parent’s complete `tools` tree and catalog unchanged. The binding records every historical-to-parent change under `tools/` and `data/catalog.json`, the individual checker file hashes, and the original and current Erdős 128 Lean declaration. Unrelated catalog entries and upstream tool updates can change. Each lane checks its actual parent-selected Formal Conjectures revision, project tree, target source, dependency lock, resolved package commits and Lean version. When the formal revision changes, lane zero also asks its kernel to identify the active theorem at the historical registered type. The aggregate retains that probe and all environment fingerprints. Each part permits up to 200 files. Workers check up to four files each with 16 concurrent lanes. Every file goes through `python3 -I tools/lint.py <source> data/catalog.json` and `bash tools/check.sh <source> <verdict.json>` on the published checkout.

The per-lane artifact `w113-clean-<part>-<fork SHA>-lane-<n>` contains the exact command arguments, status codes, raw lint and verdict JSON, stdout and stderr. A passing aggregate named `w113-clean-<part>-<fork SHA>-verified` retains all lane files plus the registration binding and `batch-verdict.json`. The aggregate verifies every source and original result hash, and requires one accepted published-source verdict for every registered target.

The structural test reads the published single-file part-001, authenticates its original ZIP and checks its upstream ancestry. It then exercises the 16-file part-002 delta and fresh static lints on a disposable local commit, replays the actual original ZIP verdicts through the aggregate, and rejects deliberately altered inputs. Its receipt distinguishes those checks from newly executed Lean verdicts.

## Preparing a checked batch for publication

From this directory, run the following after the aggregate checker succeeds. The fork checkout must be at the exact published head and contain the checker base, parent, registered sources, and stock checker files. Set the arguments to the real request, clean checkout, GitHub run and artifact IDs, original downloaded ZIP, and output directory.

```sh
python3 -S post_clean.py "$REQUEST" "$FORK_CHECKOUT" "$RUN" "$ARTIFACT" "$ORIGINAL_ZIP" "$OUTPUT" --worker-checkout "$MATH_WORK"
```

The command authenticates the original source packet and every first-pass verdict, verifies the GitHub aggregate job and the downloaded clean ZIP, and independently replays every lane. It checks the live fork branch, the one-parent source-only delta, and the prerequisites on canonical main. It writes one source, one raw clean verdict and one publisher entry per file, both complete evidence archives, and the ready-to-post PR title and filename table. A rerun accepts an identical output directory. A conflicting or already upstream target needs its own review before filing.

The worker checkout must point to `tharunekam/math-work`. The archive operation installs the complete publication packet under `release/clean-batches/verified-packets/<part>/<fork-commit>` on W113. Original files larger than 32 MiB are chunked with an ordered size and SHA-256 manifest. Existing source or packet bytes must match the accepted ones on every retry.
