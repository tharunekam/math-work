# Accepted Erdos1052 mod-3 H1 verification — attempt 2

The actual hosted run [46375577469](https://github.com/tharunekam/open-math-agents/actions/runs/46375577469) completed successfully at 2026-11-30T07:52:50Z. The unchanged official checker accepted the exact revised candidate. The independent downloaded-artifact audit passed 161 checks. This is acceptance of the research source commit and existing nested H1; no later clean proof PR or merge is inferred.

## Exact source and target

- Target: `Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H1.R1.H2.R3.H1`.
- Research source commit: `3b798dad20ecf7fab0187cbfcd9feeae0dd00b82`.
- Proof SHA256: `07100abc275e388dbfdbc3a17aafdb67f7457f58efea046fde6c377abc30e7c7`.
- Proof Git blob: `52d8c15ab1f7f320cb2fb127ccc1b28553bc5f0c`; 1345 bytes.
- Frozen parent reduction Git blob: `eafb101422076057818db4259acd1a3785e6e857`.
- Verification key: `f8ba08457e095be33fd73758a6475eae5113d01a0558a50d0d89fdf98dd19348`.

The entire repair consists of joining six consecutive `rw` / `norm_num` pairs with `<;>`. The actual published source exactly matches this bounded transformation of the rejected first attempt. The separate published delta review SHA256 is `01a311f79e68f12ad9810067cc8712288ccebd3b88027e6865aa0be8b862b944`. No acceptance is inherited from the first attempt.

## Actual compiler evidence

Official lint, import build, candidate compiler and official checker all exited zero. The compiled file is exactly the published source followed by:

```lean
example : _root_.OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1_H2_R3.H1 := _root_.OMA.solution
#print axioms OMA.solution
```

Compiled-submission SHA256: `a6b6a2cb4f1baed56a39eb36de043f8aa3736ca22e59122e4dc5fbebb0fc17b4`.

The complete actual axiom report is:

```text
'OMA.solution' depends on axioms: [propext, Quot.sound]
```

Only `propext` and `Quot.sound` occur; no `sorryAx` or compiler error occurs. The log retains the harmless unreachable/unused-tactic, sequencing and missing-module-docstring warnings; none was suppressed or rewritten in the evidence.

The audit checked the frozen official checker/verifier hashes, exact registered reduction and four ancestors, all nine dependency revisions, Lean 4.33.1 and pinned Elan bootstrap, request/run/head/attempt binding, published adapter identities and the separate controller review. The runtime reviewer is separate from the proof author. The adapter was mechanically prepared by this reviewer and independently reviewed by the controller before execution.

## Preserved artifact

Artifact `15357081345` is 16803 bytes. Its downloaded SHA256 `df35d2d8c71f51b819176b00997158728751f007818993c337cadacb9d1ed23b` matches GitHub's digest. Its locally computed Git blob is `00ad8fa2fe02c89ed9be3f851f3f865cc11b367d`. All 21 checksummed files match the original manifest with no unlisted artifact files. The complete original ZIP, untouched extracted evidence, complete actual job log and immutable source/metadata copies are retained.

## Mathematical scope

This proves the exact H1 for all natural bases `p` and exponents `e`: `p % 3 = 2` and odd `e` imply `3` divides `1 + p^e`; residue one, or residue two with even `e`, implies nondivisibility. Exponent zero remains included. This submission does not prove the sibling H2/H3, unresolved H4 or parent Erdős 1052 conjecture.

No local Lean invocation or remote mutation was performed by this audit.
