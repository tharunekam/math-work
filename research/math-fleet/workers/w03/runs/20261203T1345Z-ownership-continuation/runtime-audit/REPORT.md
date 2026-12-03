# MO474969 runtime and artifact audit

Audit scope: read-only inspection of existing artifacts, Git objects, dependency pins, cached modules, locks, and resources. No Lean compilation, `lake build`, shared cache modification, claim acquisition, or publication was performed. The only writes are audit files and a small private proposal staging area under this directory.

## Result

The existing exact MO474969 standalone Lean result is intact. Current statement, proof, guard, execution logs, and proposal bytes match the saved receipts. All direct imports of this proof have cached `.olean` files in both inspected runtimes. The remaining publication prerequisite is source admission followed by the statement merge; the saved kernel receipt explicitly is **not** an official OMA verdict.

The broad Formal Conjectures project cache is incomplete. Also, the two runtime directories share hardlinked toolchain/dependency files but have different lock-file inodes. Any eventual isolated checker should keep the shared dependency trees read-only and use its own writable project and output directory.

Machine-readable observations, exact paths, hashes, package pins, and resource measurements are in [AUDIT.json](sandbox:/workspace/scratch/764add3cd876/runtime-audit/AUDIT.json).

## Existing proof and receipts

Packet root:

`/workspace/scratch/5e79e4361529/investigation/w03-20261203/mo474969`

| Artifact | Exact relative path | SHA-256 |
|---|---|---|
| Statement, 979 bytes | `submission/statements/mo-474969.lean` | `1baf643fad4c12a6c016aa0b14e56e11940be43a61c59263a03467b180b827ac` |
| Proof, 8,265 bytes | `submission/proofs/mo-474969.lean` | `ba9fa537ce5e3b22962dbe714b6d5c6bfe72512a4bfdea3a09b3deba9f0465e8` |
| Guard, 8,399 bytes | `integration/stage/GuardedProof.lean` | `8f0d31800fc310f89ede69b1b8ead8c805e55a135e2f8a1f298e776747fd81cd` |
| Kernel receipt | `integration/KERNEL_RECEIPT.json` | `f5dcde1b62180bc26a9865b45fe9e6cd3858c605b641f29268f530124c8b5248` |
| Proposal | `proposal/content/proposals/mo-474969.json` | `924dd6484693ad0347e0d2f1e9a81eee4eae3d88c9254d75b3b599e9814cdac9` |

The receipt records successful statement, unchanged proof, and guarded proof executions on 2026-12-03 at 11:47:12 UTC. The guard checks the root-qualified exact statement type and reports only `propext`, `Classical.choice`, and `Quot.sound`. The intended statement skeleton contains one `sorry`; the proof's printed dependency closure has no `sorryAx`. The separate source/receipt review at 11:48:45 UTC did not rerun Lean.

The staged statement and proof are byte-identical to their submitted sources, and the guarded source is exactly the proof followed by the recorded type/axiom query suffix. These relationships were freshly checked. The saved mathematics commit is `b446e9c5453a1cf3bdc9cd5bf3bf6fbc59b5cfb6`, under `research/math-fleet/workers/w03/runs/20261203T1141Z-mo474969`.

Do not rerun `verify_submission.py` merely to regenerate evidence: it overwrites the old packet's stage, logs, and receipt. The unchanged proof already has the recorded result; admission is the next gate.

## Exact runtime locations and pins

| Item | Requested runtime | Runtime used by existing receipt |
|---|---|---|
| Root | `/workspace/scratch/993f2fea07fd/lean-env` | `/workspace/scratch/9b970b7031c0/lean-runtime` |
| Formal Conjectures checkout | `fc` | `formal` |
| Lean | `lean-4.33.1-linux/bin/lean` | `toolchain/bin/lean` |
| Lake | `lean-4.33.1-linux/bin/lake` | `toolchain/bin/lake` |
| OMA checkout | `oma` | `checker` |
| Lock | `runtime.lock` | `runtime.lock` |

Both formal checkouts are at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Both use `leanprover/lean4:v4.33.1`; the actual Lean version reports commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, x86-64 Linux, Release. Both manifests have SHA-256 `c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9`.

Every dependency's actual Git HEAD matches its manifest revision in both runtimes:

| Dependency | Revision | Cached `.olean` files per runtime |
|---|---|---:|
| mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` | 8,322 |
| plausible | `b7eb3304aeae834b12dda98993a37f6a41f6f0bb` | 13 |
| LeanSearchClient | `5f4d51b81cbd3f6b32b156bfad9056621a040404` | 4 |
| importGraph | `16f02aa7642864af59f1ff0e384a015994db9118` | 10 |
| proofwidgets | `4be2e3d5087eeb272cf5a8853b8f9dd025ef5957` | 13 |
| aesop | `3448c0bcc5ce01b2d1546e483ec3620e32df3d0e` | 132 |
| Qq | `92c15be17b7caf78c2ad767ec40f89052d908d81` | 14 |
| batteries | `4488d40d070b9700d4d5a6aa342f0d40c31b2a2d` | 192 |
| Cli | `6130a47896ce867c6a4a55373441e59e565bad0f` | 0 |

The requested formal project has eight `.olean` files and the recorded formal project has six. `FormalConjecturesUtil.olean` is absent from both, so arbitrary next targets may need a selective project build. That is distinct from this proof: all seven direct Mathlib imports and the saved staged `OMAStatements.S_mo_474969.olean` are present. File presence was checked; no fresh compiler run or transitive closure build was performed.

## Locking and resources

The Lean executable and sampled Mathlib `.olean` files have the same device/inode numbers across the two runtime paths, with two hardlinks. The lock files have different inodes. Acquiring one path's `runtime.lock` therefore does not serialize another caller using the other runtime's lock, even though their dependency writes could collide.

Existing lock-wrapper path:

`/workspace/scratch/5e79e4361529/fleet-math-work/research/math-fleet/tools/runtime_lock.sh`

Its contract is `runtime_lock.sh exclusive|shared /absolute/runtime -- command ...`; it uses `flock` with a 30-second timeout and conflict exit code 75. This audit did not acquire either lock.

At 13:52:30 UTC the filesystem had **977,760,256 bytes available** (approximately 0.91 GiB), and `/proc/meminfo` reported **6,501,773,312 bytes available RAM** (approximately 6.06 GiB), with no swap. No Lean, Lake, compiler, or `flock` processes were observed, and `/proc/locks` was empty. These are point-in-time observations, not a reservation or a guarantee for a future run. Avoid duplicating the dependency cache.

`bwrap`, `flock`, `timeout`, Python 3, Git, zstd, and tar are installed. The two full runtime directories are not independent disk allocations because their shared hardlinks make naive sequential `du` comparisons misleading.

## Original official checker contract

The local checker checkouts are at `c7d2028757a8074b03533f725cf054a7aaa1c00c` (requested runtime) and `f708c6717880edbf799350a04cad219a45585209` (recorded runtime). The bytes of `tools/check.sh`, `tools/lint.py`, `tools/oma_stage.lean`, `tools/proof_checkout.py`, and `data/catalog.json` in both copies match the last previously cached canonical base `d5709df4bc50c15201ddf2692c2ad1e415608990`. A later exact Git-object comparison also confirmed that all five files match parent-specified current upstream base `7a8ce44bd50aaab142bd743ae17bc552fc73b00c`.

`tools/check.sh` SHA-256 is `28dd2e8934f27c1029a5b8a24637c8c8082c22171a6688e9ca36c373f9854fcf`.

After admission and the statement merge, the unmodified checker entry point, run from a clean candidate repository, is:

```bash
env PATH="/workspace/scratch/993f2fea07fd/lean-env/lean-4.33.1-linux/bin:$PATH" \
    OMA_FC="/absolute/private/fc" \
    LEAN_NUM_THREADS=1 \
    GIT_NO_LAZY_FETCH=1 \
    MATHLIB_NO_CACHE_ON_UPDATE=1 \
    bash tools/check.sh proofs/mo-474969.lean /absolute/private/verdict.json
```

This is a documented command template, **not a command executed by this audit**. `/absolute/private/fc` must be an isolated writable formal project at the catalog's exact pin, with existing dependencies mounted or otherwise protected read-only. The shared `fc`/`formal` directories should not be supplied as writable checker projects: `check.sh` can modify the lake configuration, create prerequisite libraries, build modules, and write/delete submission files. The candidate repository must contain the admitted canonical statement/prerequisites and original checker/data files.

The original script lints with `python3 -I`, checks the exact formal repository HEAD, gives optional selective staging 60 seconds, gives `lake build` 1,200 seconds, and gives the submission Lean process 1,800 seconds. It performs the root-qualified type guard and axiom checks. `check.sh` by itself imposes no memory cap. The inspected batch configuration uses `CHECK_MEM = "6G"` and an outer timeout of 3,400 seconds with a 30-second kill grace period; its isolation uses bubblewrap and private writable project/output directories. Those are separate batch-wrapper settings, not automatic guarantees of the bare command above.

## Proposal admission inputs

The prior preflight is under the continuation directory, not under the mathematics packet:

`/workspace/scratch/5e79e4361529/investigation/w03-20261203/resume-brave-1316/proposal-preflight`

It contains the unchanged proposal, original validator and all duplicate-check data. Its 13:29:15 UTC receipt records a successful run against base `d5709df4bc50c15201ddf2692c2ad1e415608990`, with the exact command:

```bash
python3 -I tools/proposal_check.py content/proposals/mo-474969.json
```

Its full proposed diff was only `A content/proposals/mo-474969.json`. The old 13:41:42 UTC publication record observed no successful new branch or PR after a blob-upload timeout; this is historical evidence, not a fresh publication-status claim.

Fresh validation against `7a8ce44bd50aaab142bd743ae17bc552fc73b00c` **passed**. The exact commit was fetched into a private object store; its tree is `1643dd13fba6415a7133d1523f5804b886df5671`. The canonical proposal, statement, and proof paths are absent. The original validator and all four catalog inputs match the earlier base, and this base has no proposal JSON files. The unmodified command returned exit 0 with `content/proposals/mo-474969.json: OK`. The author check for `tharunekam` returned no errors; neither this ID nor normalized title appears among the 62,802 known IDs and 62,362 normalized titles. The proposal bytes are unchanged.

Run directory:

`/workspace/scratch/764add3cd876/runtime-audit/current-proposal/stage`

The detailed current-base evidence and exact command are in [proposal-validation-receipt.json](sandbox:/workspace/scratch/764add3cd876/runtime-audit/current-proposal/proposal-validation-receipt.json). This establishes proposal validation, not publication. An optional later whole-index patch reconstruction encountered one unrelated uncached promisor object; it was stopped without expanding the cache. No new patch/tree receipt is claimed, and this does not affect the completed validator or exact-base absence checks.
