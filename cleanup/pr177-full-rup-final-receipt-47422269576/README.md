# Independent review of the complete northwest catalogue refutation

The hosted run on `aa613ffbd9ef33b0ab94d2bd4fc0bbf2bb11e9e3` completed successfully. Its final theorem states that no Boolean assignment satisfies the 56,519 input clauses of the concrete catalogue database. The audit verified the theorem type directly in the compiler output. The transitive axiom report lists `propext`, `Classical.choice`, and `Quot.sound`. The physical interpretation of the catalogue and the full A214294 packing theorem still require separate evidence. [Run 47422269576, job 145353592077](https://github.com/tharunekam/math-work/actions/runs/47422269576/job/145353592077)

```lean
Packing35.CatalogRupReview.catalog_refutation :
  Packing35.CatalogRupCore.Impossible Packing35.CatalogRupReview.catalogDB 56519
```

| Evidence | Count or SHA-256 |
| --- | --- |
| Workflow artifact 15891806122, 79,979,777 bytes | `484817499d0ef0730375db073be1bb6040991ef7b1f52a52cbbe09d28a70703d` |
| Final receipt, 50,390 bytes | `d926adb8aa624be0099aba9971917a9ce2c8770cd67ef250636f8f03e83f5ce7` |
| Exact verification request | `ff6115b73aecc11ddd6252a13bbcc3db92a7c4c0572f5225687a04e38acd036e` |
| Source and compiled-object records | 166 pairs, including 8 verified inherited objects |
| Fresh job compilations | 78 proof groups, 1 assembly module, 78 group audits, 1 final audit |
| Unique declarations | 19,836 step lemmas, 78 group summaries, 1 assembled refutation and 12 dependencies |
| Raw reports in the independent audits | 20,005 covering 19,927 unique names. Each of the 78 group summaries appears in its group audit and in the final audit. |
| Certificate replay | 56,519 input clauses, 19,836 positive additions and 1,183,030 backward hints. Final dense index 76,354 maps to original LRAT clause 95,902, the empty clause. |

The independent verifier checked the byte bindings of the final receipt, request, compiler ledger, module sources, compiled objects, raw logs, named shard receipts, generated manifest, canonical statement and lockfile. It compared each raw audit output to its actual Lean source command and checked the type and dense range of every one-step lemma. For the eight reused objects it matched the prior successful compiler ledger, current artifact bytes and the request's prior-object pins. The 158 current compiler invocations each exited zero. The review did not run Lean again. [Immutable input packet](https://github.com/tharunekam/math-work/tree/aa613ffbd9ef33b0ab94d2bd4fc0bbf2bb11e9e3/verification/math-fleet/20261204T1828Z-catalog-53e3f53c6189/hosted-lean-catalog-full-atomic-v1)

A second check decoded every in-range row of all three compiled Lean trie sources, then compared the results with the original DIMACS and LRAT files. It reconstructed live original clause IDs, mapped hints to the compiled dense numbering, and replayed unit propagation through the final conflicting hint of each addition. The full replay reached the original empty clause. It establishes the identity and unsatisfiability of this concrete Boolean input.

The final receipt marks official checking, full-root acceptance and publication readiness false. The original A214294 owner retains responsibility for integrating the catalogue theorem with the physical-prefix proof. [Owner PR 177](https://github.com/tharunekam/math-work/pull/177)

## Evidence and replay

[Independent verification results](review.json) give the complete pins and outcome. [The original final receipt](research-helper-receipt.json) is the exact 50,390-byte final archive member. [The per-module inventory](record-inventory.json) records all 166 source, compiled-object and compiler-log bindings. Exactly eight objects come from the original checker run 47405204675. The original packet manifest identifies the source and driver at fixed Git objects, and the saved workflow and metadata identify the executed run. [Pinned inputs](pinned/)

The request SHA-256 is `ff6115b73aecc11ddd6252a13bbcc3db92a7c4c0572f5225687a04e38acd036e`. The atomic driver SHA-256 is `ecb7d289cf38454cf00f0da07d0a7020c01075cc1b3f4fccf8c9cb6d10087378` and the atomic generator SHA-256 is `b569fe4ee84bc1b3d0f8ef3dfa3ec692ef36c5a5939902de90623804232ae193`. The compiled root source SHA-256 is `e48e7d646109c1dc82031de5b399bd6c6a5e4790229ca772999ad3254591d6de` and its object SHA-256 is `c2855e695643ca307624fa2eb4e9f226aa7932792ffc48d8241684a2597dc8de`. The pinned packet's source and preflight files describe its state before compilation. The final receipt records the completed run. [Source provenance](pinned/source-provenance.json) · [Commit-pinned verification request](https://github.com/tharunekam/math-work/blob/aa613ffbd9ef33b0ab94d2bd4fc0bbf2bb11e9e3/verification/math-fleet/20261204T1828Z-catalog-53e3f53c6189/hosted-lean-catalog-full-atomic-v1/helper-request.json)

While the original Actions artifact is available, run these commands from this directory to reproduce the audit. The Python verifier checks the archive hash before inspecting any member. It uses only the standard library and executes no code from the artifact.

```sh
gh api repos/tharunekam/math-work/actions/artifacts/15891806122/zip > artifact.zip
python3 review.py
```
