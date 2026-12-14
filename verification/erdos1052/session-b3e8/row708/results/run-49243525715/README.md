# Exact E1052 row708: proved and independently authenticated

Session `sess-20261214-0606-b3e8`.

This packet proves the unchanged original ordinary row708, base 15661, original index 479, search depth 53, original cutoff exponent 49. It retains the original full seed and certificate. It is a finite row result; it does not establish the complete H3 theorem or a stock checker verdict.

## Actual verification

GitHub Actions run [49243525715](https://github.com/tharunekam/math-work/actions/runs/49243525715), job 151495604793, completed successfully at control commit `77ea723ef5d737cd4e48dcd518d3c2649f85d307`, using ownership from `d879b5e3fc4b4968a7e7a5468568ad4f408fdcca`.

The complete artifact has 8904958 bytes and SHA256 `fc5cc07cddeddcfa146bc32f0b96c1be8a78f284021be0a9c5678441a6949ff2`. It was downloaded in full; all 396 ZIP file members were CRC checked and independently hashed, including all 34 native objects. The original Actions artifact is retained; binary copies are not duplicated in Git.

All69 proof commands passed: a compiler version check, 34 strict module compilations including the axiom audit, and34 separate target kernel replays. Each compilation retained `--trust=0 -j1 -DElab.async=false -DwarningAsError=true -M3500`; compilation and kernel replay retained their 300-second bounds. the 50 exact named axiom reports contain only the three accepted standard axioms. Every231 bootstrap/proof stdout, stderr and resource stream was recovered and authenticated. Source snapshots and the literal signature guard remained identical before and after the gate.

The independently checked peak proof process-group RSS was937562112 bytes. Runtime provenance, the official Lean 4.33.1 release digest, and all three complete runtime identity inventories were checked from the preserved receipts. The reviewer did not independently redownload the compiler release and did not run new Lean.

The kernel replay was the exact recorded separate-module `leanchecker --verbose MODULE` command. No claim of a fresh transitive replay is made.

## Source integration

Import `lemmas.E1052SessionB3e8.Row708.Final` and use:

- `E1052SessionB3e8.Row708.position`
- `E1052SessionB3e8.Row708.accepted`
- `E1052SessionB3e8.Row708.closed`

the 29 newly proved owned modules are listed in `source-index.json`. They use the already verified pinned PureNumericDefault, Composition, and Adapter inputs named in `source-manifest.json`. The original unproved cell source is not imported. An exact literal contract is preserved separately. The untrusted generator produced 27 bounded segments; all transition and closing obligations passed the fresh proof gate. Source provenance distinguishes generated proof files from the triggering control commit.

## Preserved evidence and reproduction

`full-text-receipts.json` contains all 241 exact UTF-8 receipt texts and their byte/hash bindings. `unpack_receipts.py` restores and verifies them. The canonical result, complete commands, source/input/generated manifests, archive-member inventory, raw job log, GitHub API records, and both authentication summaries are preserved as readable files.

The shared `external-authenticated.json` and `transport-config.json` bind rows 706 and 708. To reproduce both reviews, place this packet's common authenticators and metadata in a fresh directory. Put each row's `api/run.json`, `api/jobs.json`, `api/artifacts.json` and `job.log` under `row706/` or `row708/`, named `run.json`, `jobs.json`, `artifacts.json` and `job.log`; put the original ZIPs beside those directories as `row706.zip` and `row708.zip`. Run `python3 -I -B authenticate_log_transport.py`, then `python3 -I -B authenticate_archives.py`. These scripts authenticate existing evidence and execute no Lean.

Independent second review: report blob `fc48005447e6950ac0cd1f980e131dc2976b2154`, reviewer `9beb4c07957c299365c3ed8148dfbb3bba9182b5`, and fresh API/log/source index `8b317b7d0548aed0c7796fb8152fb64a225f1e49`.

No ownership, ref, or ledger mutation was performed by the reviewing subagent. Root publishes these files and releases the exact claim.
