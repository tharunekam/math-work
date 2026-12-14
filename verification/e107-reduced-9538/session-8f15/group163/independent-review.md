# Independent Group163 prelaunch review

**Approved to execute the exact reviewed hosted gate. Lean acceptance remains pending.**

The current checker rejected the original root because it has 410 local definition names against a limit of 300. I independently derived the new 322,143-byte root from the immutable original: remove exactly 128 once-used private `Segment.leaf` declarations and replace each unique reference with its unchanged parenthesized body. The entire resulting file matches the candidate byte-for-byte. It has 282 local definition names; all other root text, public signatures and original credits are unchanged. The original source and the other nine candidate files are preserved.

I independently reran all six current lints in a separate review tree. Every process exited 0 with empty stderr, exact expected theorem/import/target fields and hypothesis counts; each stdout is byte-identical to the saved successful preflight. The original failure is retained.

The unchanged leaves cover 59+33+1 cases in `[163,222)`, `[222,255)` and `[255,256)`. Removing each wrapper's 64 namespace bytes recovers its original source. The unchanged closure applies the original intermediate reducer to these three unconditional solutions, yielding exactly quadrant.H2.

The driver changes only its owning-session guard. Workflow changes are names, paths, current upstream pin and the new root path. I matched all 103 trusted tools/data identities and six canonical ancestors against upstream `6a8403e5848170a4350f7f586fed9d3298455316`. The required six stock checks, fourteen strict compiler/kernel pairs, sixteen literal type examples, twenty-eight standard-only axiom reports and thirty-four commands remain intact. Native kernel checks replay freshly compiled candidate objects with `leanchecker -v`; they do not use `--fresh` import-closure traversal. The Group366 prerequisite is bound to its authenticated report.

`independent-review.json` binds the exact reviewed hashes. This review establishes source equivalence and readiness for the full gate. It does not establish new Lean acceptance, completion of Group163, all 990 cases or the registered root.
