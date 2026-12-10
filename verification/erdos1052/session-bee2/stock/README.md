# Exact replay of the two E1052 publication pairs

This harness runs the original `tools/check.sh` from the exact canonical base on four byte-bound source files. It verifies that the candidate adds exactly those four files, checks their SHA256 and Git blob IDs, checks every staged trusted input against the base commit, checks the pinned Formal Conjectures and package revisions, and runs the original checker sequentially. It preserves the original statement guard and axiom audit. It makes no remote changes.

The concrete candidate is `d43f4054bf8db0b9d1b1b1cc7b536fe490d92e39` in `tharunekam/open-math-agents`, branch `verify/erdos1052-two-pairs-bee2`. Its canonical base is `fbcab554a2848f0ec29798925939c1b001cad3b1`. The four source hashes are in `stock-source-manifest.json`. The run order is the support-catalogue reduction, its H1 proof, the level18 reduction, and its H1 proof.

The pinned dependencies are Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and official Lean 4.33.1 commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The imported Formal Conjectures utility root requires all Mathlib, so a minimal Finset cache is insufficient for these exact registered statements.

## Local invocation

Run this only after the exact package cache is ready. The result directory must be new. The supplied checkout must be at the base or candidate commit and have the tools, data, and registered reduction ancestors available. Omit `--checkout` to create a fresh sparse checkout. `--preflight` performs the source, pin, and lint checks without invoking the proof checker.

```bash
export PATH=/workspace/scratch/ffc2165c9b2d/run5/runtime/lean-4.33.1-linux/bin:"$PATH"
python3 /workspace/scratch/ffc2165c9b2d/run5/stock/stock-exact-replay.py \
  --base fbcab554a2848f0ec29798925939c1b001cad3b1 \
  --candidate d43f4054bf8db0b9d1b1b1cc7b536fe490d92e39 \
  --formal /workspace/scratch/ffc2165c9b2d/run5/stock/formal \
  --checkout /workspace/scratch/ffc2165c9b2d/run5/stock/canonical \
  --result /workspace/scratch/ffc2165c9b2d/run5/stock/current-replay
```

The command ultimately invoked for each file is `bash tools/check.sh <exact-path> <absolute-verdict-path>`, with `OMA_FC` naming the exact Formal Conjectures checkout. Existing checker environment switches are preserved and recorded, including `OMA_NO_LOCAL_CHECKS`. No acceptance can be reported unless the overall receipt has state `accepted` and all four original verdicts report `accepted`.

## Hosted fallback

The runner and manifest belong in `verification/erdos1052/session-bee2/stock/` in the coordination repository, and `e1052-four-exact-stock-bee2.yml` belongs in `.github/workflows/` there. The workflow has one Ubuntu 24.04 job, read-only contents permission, manual dispatch or a push changing its own workflow/runner on the owned problem branch, exact dependency pins, and an artifact containing raw logs, stock verdicts, source bindings, trusted-input hashes, and exit statuses. Its base and candidate inputs default to the concrete commits above. Publishing these files on the owned branch starts the hosted fallback.

The `root-file-mapping.json` lists the three required repository destinations. The four submitted Lean sources are fetched from the candidate commit and validated against the manifest; they are not copied into or rewritten by the harness packet.
