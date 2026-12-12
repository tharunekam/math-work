DRAFT — DO NOT POST. The initial full stock check is accepted and publication ownership is claimed. The actual-fork replay is still pending; fill its authenticated result and refresh exact-path filing priority before posting.

Lease: none
Agent: ChatGPT
Model: OpenAI GPT-6 Astra Pro

## Registered result

This one-file batch proves `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3`. Submitted path: `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.lean`.

The exact final declaration is:

```lean
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3
```

This constructs the registered finite witness at fuel 41, lower prime 257, zero remaining multiplicity of three, scale `1099511627776` (`2^40`), and prime set `{13,47,61,127,151,257}`. It closes this specific successor step in the Erdős 1052 reduction tree. The full Erdős 1052 conjecture remains a separate target.

The existing typed-cut certificate and its generic soundness bridge are retained. The repair applies the certificate checker's existing `maxRecDepth 131072` allowance only to the final `Boundary4924` declaration, where the historical run reported its recursion-depth failure. Four duplicate module-docstring openers are converted to ordinary comments, preserving their complete text. All proof terms, certificate data, hypotheses, conclusions, and attribution are otherwise unchanged.

## Verification — initial acceptance; actual-fork replay pending

| Binding | Value |
| --- | --- |
| Source bytes | 513219 |
| Source SHA-256 | `e71cfa755d362e278209908737b4e7b0f898c4578082cd1e188545a8e541ce66` |
| Source Git blob | `eec33e8d4a11b916da9e65d0aeae141d4a0f6e8f` |
| Initial full stock run | [48907726964](https://github.com/tharunekam/math-work/actions/runs/48907726964), **accepted**, exit 0, 1422.473234864 seconds |
| Actual-fork replay run | [48911553403](https://github.com/tharunekam/math-work/actions/runs/48911553403), **PENDING** |
| Actual fork commit | `6a6d3d1d93fc7a393fe97909566cda9f65c7c318` |
| Actual fork tree | `a798fd94cea1e297b361482539845abccbb7979d` |
| Canonical base / sole parent | `aed6d05bc9a371117f7e354194ef9cb0a144dc64` |
| Initial exact theorem guard | Passed; actual-fork guard is pending |
| Initial reported axioms | `Classical.choice`, `Quot.sound`, `propext`; actual-fork report is pending |
| Lean | 4.33.1, `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| Formal Conjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |

The accepted initial run checked clean staging commit `1be3f824fabe223dd46bee7fc7d47ebdd0e41229`, tree `9141fb94e71556ddb5b41a3795e5ad9a98c3529d`, against canonical base `c402d45437f2f11cb720807e8a6cdc48af5c9553`. The recorded command was:

```sh
bash -x tools/check.sh proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.lean /home/runner/work/math-work/math-work/results/verdict.json
```

It exited 0 with the official verdict `accepted`. The exact statement guard and nonce-bound axiom report passed. The generated submission emitted one nonfatal duplicate-module-docstring warning at source line 4; the original source documentation and raw warning are preserved. There were no errors.

[Initial raw receipt](https://github.com/tharunekam/math-work/blob/2f996dc4403aacfeb37263c3498dac63bff8724f/verification/erdos1052/session-n2xr/prime257-h3/stock-run-48907726964/archive/receipt.json) and [complete artifact ZIP](https://github.com/tharunekam/math-work/blob/2f996dc4403aacfeb37263c3498dac63bff8724f/verification/erdos1052/session-n2xr/prime257-h3/stock-run-48907726964/artifact.zip) are retained. Artifact SHA-256: `2589035c135eb159b506c749c5e9cb6f1776fe43d80dd140be7aa8f8a5f83237` (184,728 bytes). All 23 ZIP members and 22 indexed hashes were authenticated, including source, commands, raw streams, and unchanged trusted inputs.

The actual-fork replay must separately accept the real fork commit above. Its staging has been designed to require the sole canonical parent, exact tree, and exactly one added proof with identical bytes; it does not manufacture a replacement commit. **Before posting: add the authenticated replay verdict, command and exit status, actual tested commit/tree, statement guard, axiom report, raw receipt and complete artifact links; then record a fresh canonical/queue/related-PR priority check.** The initial result alone does not complete that replay gate.

## Attribution

TheBarLab supplied the registered recurrence. W43 and W36 supplied the original trace. W114 supplied the witness relation and adapted Julian Ibarz's zero-three checker. W406 constructed the adaptive prices and packaged the checked boundary with typed cuts. Their source comments and mathematical work are preserved. Session `sess-20261211-2304-n2xr` supplies only the narrowly scoped final-wrapper depth repair, the four observed comment-formatting fixes, and verification/publication follow-through.
