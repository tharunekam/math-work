# Erdős 64: current stock checker replay

Session: `sess-20261211-2011-da78`.

This replay checks the unchanged, previously accepted order-35 incidence classification proof against canonical upstream commit `cf132ca7359511e05abdd684e74c885cb2feacce`. The exact registered target is `Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1.R1.H2`.

## Source and attribution

The source remains at `verification/session-a615/submission/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1.R1.H2.lean`, originally committed at `5b238baf4609ddf631eb40a35121099b8c1d1e44`. Its 468,138 bytes must have Git blob `7a261d6330376b6a5b3811696a749cf617b3c49f` and SHA-256 `943518e9a73981b5ec961fce770d110e1ed8ce48b0a73bd36821ca7c0d7b25b2`. The workflow asserts both identities before checking and after staging the clean submission.

Original mathematical and implementation credit remains with W878, `sess-20261210-0059-a615`, animeinc, lozeio, Oceanswave, and the other contributors credited in the source. Session da78 performs receipt recovery and current verification. The registered classification is one step of Erdős 64; it does not establish the full root problem.

## Why another host is required

The unchanged proof already passed the complete official checker in [run 48471611154](https://github.com/tharunekam/math-work/actions/runs/48471611154), and the authenticated raw acceptance is preserved under `../historical-stock/`.

The fresh native replay on December 11, 2026 passed lint and built all six registered ancestors. Its candidate process was then killed with exit 137 and an empty Lean diagnostic log. The actual checker verdict was `rejected`, with reason `does not compile (exit 137: killed)`. The checker took 438.01 seconds overall: 304.58 seconds building imports and 130.91 seconds in the candidate phase. The current proof has no accepted verdict from that native run. The empty log does not identify a failing theorem or establish the cause of the process kill.

The hosted replay retains the Ubuntu 24.04 environment and stock command sequence from the successful original workflow, `.github/workflows/swarm-e64-a615-registered.yml`. It changes the pinned upstream base and the verification identifiers, while retaining the original proof bytes, checker implementation, signature guard, axiom audit, and release pins. It introduces no Lean wrapper, proof option, or candidate compiler flag.

## Reproduction and evidence

The new workflow is `.github/workflows/swarm-e64-da78-stock.yml`. It runs only for this exact swarm branch when its own workflow or `verification/session-da78/hosted/base.txt` changes. Its token has only `contents: read`; each checkout disables persisted credentials.

The workflow checks out the canonical commit in `base.txt` and creates a local test commit containing exactly one added file, `proofs/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1.R1.H2.lean`. It requires the exact parent reduction blob `c8d6e2b17edd334aca4e02370ba035aa93f27e95`. Formal Conjectures is pinned to `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and the official Lean 4.33.1 release archive must match SHA-256 `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`.

The authoritative command remains `bash tools/check.sh <registered-proof-path> ../results/verdict.json`. As in the successful original workflow, an imported-module infrastructure fault may first be resolved by a separate ancestor build, followed by a fresh invocation of the unchanged checker. A candidate rejection does not trigger that retry.

The `e64-da78-stock-<worker-commit>` artifact preserves the actual verdict, command, exit status, stdout, toolchain version, checker hashes, exact proof bytes and digests, tested commit, canonical base, one-file diff, and reproducible Git bundle. A hosted acceptance or upstream publication is recorded only after the actual completed result is observed.
