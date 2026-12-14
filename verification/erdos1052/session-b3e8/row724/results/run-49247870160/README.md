# Exact E1052 row 724: proved and authenticated

Session `sess-20261214-0606-b3e8`.

This packet proves the unchanged original ordinary row 724, base 18133, original index 570, search depth 53, and cutoff exponent 53. The complete original seed and certificate are preserved. This finite row result does not establish the complete H3 theorem or a stock checker verdict.

## Actual proof evidence

GitHub Actions run [49247870160](https://github.com/tharunekam/math-work/actions/runs/49247870160), job 151510257833, completed successfully at control commit `919c9841e79e6f8b7029699675bb01d1a8ffab0e`. Ownership came from `64d4f91e171d6466d8e327e7edc40467a29857ee`.

The complete Actions artifact contains 8959958 bytes and has SHA256 `30ca5e56b5fbe357498a9148d8a3f4127d07dc93e777d98d4a1da483659312a8`. Both complete ZIP digest and all 406 member CRCs and hashes were independently checked, including all 35 native objects. The original artifact retains binaries; they are not duplicated in Git.

All 71 proof commands passed: the compiler version check, 35 strict module compilations including the axiom audit, and 35 separate target kernel replays. Every compilation retained `--trust=0 -j1 -DElab.async=false -DwarningAsError=true -M3500`. Proof compilation and kernel replay each retained their 300-second bound. All 51 exact named axiom reports contain only permitted standard axioms. Every one of the 237 bootstrap/proof stdout, stderr, and resource streams was authenticated.

Source/input bindings and runtime identities were preserved before and after the proof gate. The peak sampled proof process-group RSS was 941654016 bytes. The receipts bind the official Lean 4.33.1 release and three complete runtime inventories. Review of this archive did not independently download the compiler release or run new Lean.

The actual kernel command was the recorded separate-module `leanchecker --verbose MODULE` invocation. No fresh transitive replay is claimed.

## Source integration

Import `lemmas.E1052SessionB3e8.Row724.Final` and use:

- `E1052SessionB3e8.Row724.position`
- `E1052SessionB3e8.Row724.accepted`
- `E1052SessionB3e8.Row724.closed`

All 30 newly proved modules and the separate exact literal contract are listed in `source-index.json`. The modules use the already verified pinned PureNumericDefault, Composition and Adapter inputs in `source-manifest.json`. The original unproved cell source is not imported. The untrusted generator produced 28 bounded segments; every transition, final cursor and original closing obligation then passed the fresh proof gate. Generated proof sources are accurately distinguished from files present in the launch commit.

## Receipt reconstruction

`full-text-receipts.json` contains all 247 exact UTF-8 texts, byte lengths and hashes. `unpack_receipts.py` restores and authenticates those texts. Separate readable files preserve the canonical result, commands, source/input/generated manifests, member inventory, actual raw job log and GitHub API observations.

The common `external-authenticated.json` and `transport-config.json` bind rows 719 and 724. To reproduce both reviews in a fresh directory, copy the common authenticators and metadata there. Place each row's API files under `row719/` or `row724/` as `run.json`, `jobs.json`, `artifacts.json`, alongside its exact `job.log`. Put the original ZIPs beside these directories as `row719.zip` and `row724.zip`. Run `python3 -I -B authenticate_log_transport.py`, then `python3 -I -B authenticate_archives.py`. These tools authenticate existing evidence and execute no Lean.

The root agent publishes the separately performed independent review with this packet before releasing the exact ownership claim. This reviewing subagent made no ref, ledger or ownership change.
