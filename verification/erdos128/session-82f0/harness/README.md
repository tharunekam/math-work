# Exact E128 donor support verification

This packet checks a conditional donor lemma. It does not run the registered OMA checker or prove the full Erdős 128 conjecture.

The theorem uses W9061604's original `SparseOn true` and `ImageRegion (3 : Fin 4)`, together with an explicitly stronger independent-set bound. The original domain has **strict** heavy mass greater than one half and zero weight outside its occupied mask. Its `Fin 14` representation has 13 active vertices. Credit remains with W9061604 for the donor/certificate inputs and W9061605 for the registered integration.

## Current upstream pins

`current-upstream-contract.json` records a fresh native and connector observation of upstream main `565ebe54e5f2cd90494039b7e6b81c7528f17821`. The current stock checker requires the Formal Conjectures revision from the catalogue, currently `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Its actual toolchain and nine-package manifest agree with `pins.json`: Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

No Lean, leanchecker, Lake or Elan executable was found on the local PATH or the examined prior runtime paths. No local compiler installation was attempted.

## Freeze one exact milestone

Commit the source modules, immutable donor input copies and exact certificate first. Then freeze a request, for example:

```sh
python3 -I verification/erdos128/session-82f0/harness/freeze.py \
  --repository . \
  --source-commit a978d18a2919fe113ad9772cc9538ebdfa46c332 \
  --alpha 5/14 \
  --certificate verification/erdos128/session-82f0/search/alpha-5-14.json \
  --output verification/erdos128/session-82f0/harness/requests/5-14.json
```

The request contains the exact commit/tree, all Lean source lengths, Git blob IDs and SHA256 values, the certificate binding, named declarations, and a literal independent theorem contract. The contract writes out the independent-set predicate and rational alpha instead of trusting the generated `independentBound`, `alternateHeavyDomain` or `alpha` definitions by name.

`run.py` reads every proof and donor source with `git show <source_commit>:<path>`. A later change of the working files to 9/25 or 3/8 cannot alter the 5/14 replay. Different thresholds require distinct request files; the freezer refuses overwrite.

## Verification stages

1. `prepare.py` authenticates the official compiler distribution SHA256, checks the compiler commit, the Formal Conjectures commit/toolchain, and all nine actual dependency revisions. It exports the genuine Lake import path. Bootstrap downloads are enabled only when explicitly requested on GitHub Actions.
2. `run.py` checks all source bindings, compiles originals and generated modules topologically with `-j1 -DElab.async=false -DwarningAsError=true`, and independently runs `leanchecker --verbose` on each actual object.
3. The independent exact-type module is compiled and independently kernel-replayed.
4. A separate Lean process freshly imports all objects and prints named axiom dependencies. Every certificate cell, assembled certificate, final donor theorem and independent type theorem must report only `propext`, `Classical.choice` and `Quot.sound`.

Every attempted command records its argument vector, working directory, UTC timestamps, elapsed time, actual return code and timeout outcome. Original stdout and stderr are retained separately as bytes, including carriage returns and undecodable bytes. Sources, resulting objects, request and environment bindings, final verdict and a SHA256SUMS index are retained.

`passed` means this exact conditional support packet passed those gates. `registered_stock_verdict` remains null. Environment and compilation failures must be retained as actual failures; a successful certificate calculation alone is not a Lean result.

## Hosted activation

`workflow.draft.json` is an inactive workflow template. The dedicated `.github/workflows/erdos128-session-82f0.yml` must be covered by the live SWARM claim before copying it there. That extension was separately confirmed by the proof owner. No workflow is activated merely by placing this draft in the evidence directory.

Create `active.json` only for a reviewed, frozen request. It must contain `request`, `request_sha256`, `source_commit`, `alpha`, and an explicit attempt label. The workflow checks the request binding before installing anything. Its push filter responds only to the dedicated workflow or `active.json`; evidence archival and proof-source checkpoints do not implicitly start another expensive run.

The template uses read-only contents permission, a sparse checkout, immutable source fetch, serial verification and an always-uploaded evidence artifact. Use a fresh output directory for each replay. Inspect artifact size before downloading; large original objects need not be duplicated into Git.

The proof owner coordinates the activation commit and non-forced remote update. This harness directory does not grant independent publication or full-problem ownership.
