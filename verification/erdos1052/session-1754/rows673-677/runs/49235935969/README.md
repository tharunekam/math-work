# Exact original Erdős 1052 rows 673 and 677

Both scoped original rows are proved with the unchanged accepted Row607 verifier and Lean 4.33.1, compiler commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. This result covers two finite certificate rows, not the registered H3 or the whole problem.

Actual run: https://github.com/tharunekam/math-work/actions/runs/49235935969 (attempt 1), executing commit 0a50a2ce6ab64c8b00893d6221c05135d9c21b73. Jobs 151470653156 and 151470652875 correspond to rows 673 and 677. Both completed successfully. See parent-acceptance.json and each row's independent-authentication.json, text-review.json and log-archive-crosscheck.json.

Each row has 23 full-cursor transitions, 25 new proof sources, three unchanged Init-only dependency sources and an independent original-literal contract. The 29 source modules and generated axiom audit all compiled with --trust=0 -j1 -DElab.async=false -DwarningAsError=true -M3500. Every newly compiled module was separately checked by leanchecker --verbose. The exact 61 commands, exit codes, clocks, raw stdout/stderr and resource samples are in rowNNN/evidence/proof/commands.json and logs/. This is target-module replay, not a claim of --fresh transitive replay. The official SDK inventory was authenticated and rechecked by the actual verifier; no local Lean rerun was used to manufacture acceptance.

The final public theorems are E1052Session1754.Row673.position/accepted/closed and the corresponding Row677 names. Independent contracts restate all three original types, including the complete hexadecimal certificates, positions714/47, bases21577/4217 and exponent53. The final closure follows from all checked transitions through the existing residual composition theorem. Only the standard axioms propext, Classical.choice and Quot.sound occur in the46 named recursive reports per row.

The immutable original certificate source is61fa3e91347285df3e135ed9ecc204f34b9a0f56. Dependency source bytes and the unchanged verifier are pinned to32049b3a952a5d78df0eb3d8497e9c4c9f778a66; the untrusted generators are pinned to4df80eecba8f1cc2154e643d701acc38df2621e3. The authenticated evidence includes all exact staged sources and source-manifest.json, so file/module mappings are explicit even where a staged dependency path differs from its repository input path. To reproduce, use the recorded controls and exact pins; generated objects never enter the fresh proof staging.

Original hosted receipts retain source_commit:null because generation occurred before source publication. A separate source-commit-binding.json records the later immutable source commit and exact Git objects. Likewise the original hosted PENDING review fields are historical; the additive independent receipts record completed ZIP/native/source/log authentication without rewriting the run.

Original certificate/search authors Witeg, d425,324f and ced9 retain credit; residual composition/adapter are f2f3 work; the accepted segmentation/checking method is7a76 work. Session sess-20261214-0557-1754 completed these two exact instances and their evidence.

## Evidence packaging and publication transport

The complete original textual evidence for each row is retained losslessly in rowNNN/text-evidence.tar.gz (299 regular-file members each). Its digest and member inventory are in compact-evidence-manifest.json. The common exported proof sources, command receipts, stdout/stderr and source manifests are also expanded under rowNNN/evidence/. Runtime inventories, detailed samples and all other authenticated text are present in the compressed archives. Decode/extract only after verifying the recorded SHA256; no native object was placed in these text archives. Original native objects were independently byte-verified inside their original GitHub artifacts.

The native source/evidence commit was prepared and rebased successfully, but a native push failed because no shell credential was configured. Publication therefore uses the authorized GitHub connector, with a freshly synchronized parent and nonforced expected-head compare-and-swap. The unpublished local commit is not represented as upstream history.
