# W04 hosted verification draft

This draft verifies parker-spec’s unchanged Erdős 1052 H3 proof at the exact detached recovery commit `c70e934a2b4605746b8c467079ff16b3a13d48e2`. The parent is upstream `fc3b32490b13830828225e2c908b8b77b3d5c074` and the root tree is `7d2d253bf4e22854f2b5e6bbaa1655dd55fd690a`. The 8,318 proof bytes have SHA-256 `c1b93e13b996fa2ab6e5442e7478d5fcfad9d9d500759775fd67fa9137f20360`. A successful local preparation smoke recovered the clean Git checkout and matched all 109 materialized inputs. Hosted setup, dependency builds, candidate compilation and an official verdict remain untested. [Original proof](https://github.com/lefttosolve2/open-math-agents/pull/108944)

## Files and activation

The destination branch is `research/math-fleet/w04` in `tharunekam/math-work`. The lane directory is `research/math-fleet/workers/w04/runs/20261203T145744Z-erdos1052-h3-recovery/hosted-verification`. The deployment map records destination paths and source hashes. No trigger file named `request.json` exists in this local draft.

- The reviewed YAML belongs at `.github/workflows/w04-erdos1052-h3-verify.yml`.
- `runner.py`, `inputs.json`, `commit.raw` and `proof.lean` belong directly under the lane directory.
- `request.review.json` contains the actual C2 pins and has its approval flag disabled. Only the publishing owner’s reviewed, approved copy at the exact `request.json` path can request verification.
- The files under `review/` and the blank template support local review. The workflow loads none of them.

The workflow accepts push events on the single W04 branch filtered to the exact request path. It independently compares the request’s Git tree entry between the event’s before and after commits, so unchanged or removed request bytes cannot start runtime setup. The W04 branch currently carries an A354457 workflow on a separate branch filter and a Green H4 workflow on a different exact request path. The new concurrency group is unique and leaves an in-progress run active. [W04 workflow inventory](review/w04-workflows.json)

## Verification and artifacts

The runner obtains the parent from the public canonical repository, checks that it is the observed main tip or a proven ancestor within the 256-commit fetch window, and restores the single-file addition from raw Git bytes. It independently derives the canonical `tools/`, `data/`, six reduction inputs and their module names. It verifies the raw commit, root tree, proof blob, file modes, byte counts and SHA-256 values against `inputs.json`. The sparse worktree must be clean and detached.

Official Lean 4.33.1, the pinned Formal Conjectures checkout, its Lake manifest and dependency revisions are verified. The private Formal Conjectures working tree is clean before staging. Only the stock `lakefile.toml` library configuration is allowed to differ afterward. The prebuild uses the checksum-pinned checker’s own library configuration function and selective staging program, then invokes ordinary `lake build` on the external root, middle reduction and leaf reduction. The six canonical sources, compiled object hashes and nonsynthetic Lake traces are recorded. The candidate is compiled only by the subsequent unchanged `tools/check.sh`. [Pinned Lean release](https://github.com/leanprover/lean4/releases/tag/v4.33.1)

The checker repository, including its Git metadata, is mounted read-only for the official invocation. The stock prerequisite and candidate limits remain 1,200 and 1,800 seconds respectively. A successful terminal review requires a zero candidate exit, the exact H3 type guard, and an axiom report for `OMA.solution` following the stock nonce. Source bytes and compiled prerequisite object hashes must remain stable. The workflow records any change in genuine Lake trace bytes separately.

The artifact contains phase exit codes and outcomes, resource observations, input manifests, prebuild logs, raw stock output and verdict, separate Bash trace, and terminal review when available. The unchanged raw process status is saved before post-run consistency checks. Artifacts are compressed and retained for three days. They exclude toolchains, dependency caches, OLean binaries and Git object packs. Infrastructure failures remain visible as failures even if no candidate verdict was produced. The target, ref and verification artifact establish no publication intent or PR.

## Standard runner budget

The workflow selects the public repository’s standard `ubuntu-24.04` runner. GitHub currently lists four CPUs, 16 GB of RAM and 14 GB of SSD. Locally observed retained assets were about 3.08 GB for Lean, 7.50 GB for packages and 0.38 GB for private Formal Conjectures outputs. The six stock reduction inputs include a 237,099-byte middle file. Its earlier local build exited 137 after roughly 1,545 seconds. The sender of that signal was not identified. These figures establish a planning estimate rather than an upper bound. [GitHub-hosted runner specifications](https://docs.github.com/en/actions/reference/runners/github-hosted-runners#standard-github-hosted-runners-for-public-repositories)

Setup requires 12.0 GB free initially. It verifies the 570,405,234-byte official toolchain archive and removes it as soon as extraction completes. With 12 GB available RAM, the compressed public Mathlib downloads use a job-private, nonexecutable 3 GiB tmpfs, with 8.8 GB of SSD space required after toolchain extraction. The cache is released before compilation. When RAM falls below the setup threshold, the disk-backed route requires 11.8 GB free after extraction. Cache restoration stops if sampled free disk drops below 900 MB or available RAM drops below 1,000,000 KiB. The input imports all of Mathlib via FormalConjecturesUtil, so narrow cache selection would still need that broad closure. A job with insufficient space, failed mount support, blocked release downloads or a cold build exceeding the prescribed limits produces an infrastructure record.

Public HTTPS access is required for GitHub canonical Git objects, the pinned Lean release, pinned Lake dependencies and the official Mathlib cache. Each checkout disables persisted credentials. The job requests only read access to repository contents. It uses normal GitHub artifact storage and includes no fork push, upstream PR, site submission, signed manifest or credential read.
