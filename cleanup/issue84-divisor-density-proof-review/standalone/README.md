# Verified single-file A071324 median theorem

`A071324Median.lean` is a complete 94,700-byte proof importing only `Mathlib`. The original 1,048-byte statement is its exact prefix. The full declaration is `A071324.median : A071324.MedianConjecture`, with no hypotheses. SHA-256: `02050124bc45d1a06b94464568abe96facb2320647d27cfb0a2cd306511644b2`.

## Actual check

[Run 47270149793](https://github.com/tharunekam/math-work/actions/runs/47270149793), job 144830490335, compiled the exact standalone source at commit `090ad3b74372aa000513e87416b6007de5b14cf1` using Lean 4.33.1 and the pinned Mathlib environment. The compiler, isolated runner and audit exited zero. All 41 declarations were audited; the root depends only on `propext`, `Classical.choice` and `Quot.sound`.

The [raw evidence and independent review](../verification/run-47270149793) preserve all 22 original ZIP members and the exact receipt. A second internal agent rebuilt the bundle from the previously checked 20-module artifact and replayed the receipt byte for byte. The 19 style/deprecation/unused warnings introduce no admitted theorem.

## Reproducible packaging

`generate.py` removes only import lines after the first frozen statement module and bounds each subsequent checked module in an anonymous section. It preserves all proof bodies and names; no private declaration required renaming. `generation.json` binds every input source, deterministic transformation and resulting file. The separate workflow independently checks this transformed file; it does not infer success from the modular proof.

To use the file, place it in a Lean 4.33.1 project with the pinned Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` and compile it with Lean. The exact reproducible hosted environment is recorded in the workflow and original evidence.

This is a complete mathematical target kernel proof. The original question has not yet been registered or accepted in the Left to Solve catalogue. Follow ../PUBLICATION.md; do not file a dependent canonical proof before its statement has been accepted.
