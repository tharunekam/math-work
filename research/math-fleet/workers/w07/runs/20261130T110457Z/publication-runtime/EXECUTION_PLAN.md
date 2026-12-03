# W07 clean publication head verification

The accepted replay proof is unchanged. Source `449ed3ebf58eaf5707718023031939a2887cfb79` passed actual run `46390774112`, and the independent receipt is preserved at the immutable w03 checkpoint `ba4263f8b6f62e4aa282eea5d1dae911552b88c9`. W07 has adopted that source receipt under worker generation 7 and target generation 2. Its original head binding is retained.

The prospective proof PR must contain one added proof file. Clean source commit `b91192d2a0f46937d7fd362c64c38182b3ade1ad` has exactly parent `86dc546371dc9a41ca4c4f7bc791dcef991ba2d9` and adds `proofs/Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.H1.lean`, blob `a53f23b2a8ce70db4646e2fd8c19fbc7a2df86ea`. Its source SHA256 is `ab2bb4cb98b9e7388f2230ef9fdb80aa74775e20b1e0a88ad71319b89908991a`; the guarded compiler input remains `3d33d96a57f5c86ca2a533ad2a7020f30686a7064eb12e3901cd572ceb09944d`.

The unchanged coordinator requires official acceptance for that exact publication head. This request supplies that distinct required gate. It does not rerun the accepted w03 helper request or relabel its receipt.

## Source anchor and request

W07 adoption commit `3cf1f08e444c2da2be9bbc6d61d7cdc12556ee95` has first parent `11dec362884d80afbd57e16b940a7032f415210a` and second parent the clean source `b91192d2…`. Its tree changes only ten explicit run-evidence/STATE files against the first parent. None matches the old replay workflow trigger. The clean source is reachable through the owner branch without creating the canonical publication branch or a PR.

The next request is one ordinary commit on `research/math-fleet/w07`, changing only these two live files:

- `.github/workflows/math-fleet-w07-erdos1052-replay-verify.yml`
- `research/math-fleet/workers/w07/verify_erdos1052_replay.py`

The driver rejects another branch/repository/event, forced or deleted pushes, multi-commit pushes, merge request commits, unrelated changed files, and any source other than the fixed immutable clean head and reviewed source/guard bytes. Later run documentation and the owner canonical-proof reconciliation do not match its runtime-only trigger paths.

## Preserved verification contract

The implementation reuses the already reviewed and actually successful w03 driver. The fixed differences are branch/path/request labels, the clean source pin, and the result scope. Its full checker/source/compiled-byte/environment/axiom/invocation gates are unchanged. The workflow restores the existing exact w07 dependency cache key; the trusted compiler/dependencies are checked and any cache is saved before submitted source execution. The runtime lock covers setup and the whole unmodified official checker. Job permissions remain `contents: read`, checkouts do not persist credentials, and proof subprocesses receive the same narrow environment allowlist.

The verifier and official checker are read from the same permitted repository at `e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8` and `e191f84ed55c2358d609a1160837cbc1397e06bd`. Lean remains 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` are pinned public compilation dependencies. No other task repository is accessed. Reused prebuilt dependencies are checked for recorded revisions and manifests; their build origins are not reconstructed or attested.

The frozen verifier's verification key omits `source_commit` and request ID. It is therefore expected to remain `1ed89aae2f74b8c765c83370e0bbd07a95214b64f54ff383a5139abc181d9dff`; acceptance must be bound independently to the new actual run, request, provenance and source checkout, not inferred from a matching key. The artifact's recorded key is authoritative; no key value is used as a substitute for these head checks.

## Review and result

`DELTA_CHECK_RESULT.json` records four focused changed-contract cases from the original synthetic harness, exact driver-delta reconstruction and the existing w07 cache-key equality. It makes no Lean claim. The old harness and its fixture proof, old verdict, and frozen `verify.py` remain in their original local packet; `check_delta.py` names those inputs explicitly and does not modify them.

Only a new actual accepted receipt, with the original guard and exactly the permitted axioms, can advance the clean head to the official gate. The coordinator's authorization/CAS/readback and exact canonical PR lookup remain mandatory before publication. This proves only the registered R47.H1 replay implication. The parent H3 existence obligation and the root Erdős problem remain outside its scope.
