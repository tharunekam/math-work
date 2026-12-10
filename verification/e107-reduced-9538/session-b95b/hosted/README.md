# Recovered hosted stock-check preparation

Session `sess-20261210-0027-b95b`. **Disabled preparation only; no CI dispatch or Lean acceptance.**

`verify.py` was regenerated after the executor workspace disappeared. Its behavior preserves the original preparation's gates: immutable candidate/event hash binding, 19 exact trusted input blobs including all six ancestors and the statement guard, official lint, the unmodified official checker, exact target/import/prerequisite/theorem fields, dependency-pin checks, and complete artifacts. This is a recovered implementation, not a claim that the prior driver bytes survived.

`pins.json` remains `ready: false` and references the provisional 424,738-byte trie source. Root must rebind the selected final source path, SHA-256, Git blob and byte count, and refresh current official upstream before activation. Candidate, driver and pins must be committed at the same workflow event SHA.

The workflow is stored as **`hosted/recovered-workflow.yml`**, outside GitHub's workflow directory. To activate after rebinding, copy it to `.github/workflows/e107-b95b-stock.yml`, set `ready: true`, and publish the complete event commit on the exact E107 shared branch. The push filter is limited to that workflow and this hosted scope; no default-branch dispatch registration is required.

The runner uses `ubuntu-latest`, the official 60-minute single-proof job budget, and no extra memory cap. The pinned, unchanged checker preserves 1,200 seconds for import building and 1,800 seconds for the submitted proof, its exact-statement guard, and its axiom allowlist. No cached E107 proof or altered kernel is introduced. The exact Linux Lean release archive is checksum-verified; `lake exe cache get` restores the official pinned dependency cache, then package Git revisions are checked.

Pinning currently reflects official upstream `2121a16b77048972ce4e09fdd425d14532a0b735`, Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean4.33.1 commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Root must review any newer upstream pin at activation.

Artifacts retain the exact source, trusted tools/ancestors, lint output, full checker stdout/stderr, official verdict, event/upstream/source/dependency bindings, runner resource facts, receipt and file hash manifest. `passed: true` requires the actual unchanged checker to accept the exact target and every bound input to remain unchanged. Setup errors, absent verdicts, and cancelled or timed-out runs are never acceptance. A slow cold cache setup can exhaust the official job limit and leave an incomplete result.

Recovered code receives static Python/YAML/shell checks and a fail-closed manifest check before publication. No Lean execution occurs during recovery. Source authorship is preserved through exact byte copying.
