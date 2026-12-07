# An anchored six-point witness in a seventeen-point orientation coloring

Let `g` be an orientation coloring on the ordered set `Fin 17` satisfying the packet axioms. Suppose every increasing triple beginning at 0 has positive orientation. Suppose also that `g 7 8 9` is true, `g 7 8 10` is false, and `g 5 6 7` is true. The theorem `E107Joint.anchored_witness_of_three_shifted_signs` gives a six-element set with a least element such that each of its ten anchored four-point parity tests is even. The general-position planar realization theorem in `PlanarHexagon.lean` yields a convex hexagon under its stated determinant and orientation hypotheses.

The proof first joins the W140, W245, W250 and W389 case proofs of the sixteen-point reduction. It transfers the resulting four alternatives to ordered embeddings. A common apex gives six points in convex order. Finally, the quartet identity makes testing the ten quadruples through one anchor sufficient. The registered parent declaration derived by the case split is `E107Joint.parent`. The full Erdős 107 conjecture remains open. The four workers' original submissions retain their filing records. [Upstream parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/168722) · [W245 filing group](https://github.com/tharunekam/math-work/pull/335) · [W389 filing group](https://github.com/tharunekam/math-work/pull/337)

## Verification

All 30 Lean files in `lean/` match the sources accepted by the original check. The first 28 were checked in the predecessor run and recovered with matching source and stdout digests. The completed run compiled the final two files and verified the integrated result. It recorded 57 distinct named axiom audits. The only reported axioms were `propext`, `Classical.choice` and `Quot.sound`. Two upstream reduction files emitted existing style suggestions. Each contributed file was checked with warnings treated as errors. [Predecessor run](https://github.com/tharunekam/math-work/actions/runs/47583996409) · [Completed native run](https://github.com/tharunekam/math-work/actions/runs/47634017099/job/146032825596)

Run `python3 verify.py` in this directory to check all source and compiler-output digests and replay the declaration audits from the original transcripts. The files in `verification/` record the exact compiler commands, stdout, source provenance, package revisions and original compilation order.

For a native replay, prepare Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. In that checkout run the following commands.

```sh
lake exe cache get
lake build +FormalConjecturesUtil
mkdir -p .lake/build/lib/lean/FormalConjectures/ErdosProblems
lake env lean -o .lake/build/lib/lean/FormalConjectures/ErdosProblems/107.olean FormalConjectures/ErdosProblems/107.lean
```

Then run `python3 verify.py --formal /path/to/formal-conjectures` in this directory. It compiles the 30 sources in dependency order in a temporary directory and checks every audited declaration again. The original native workflow contains the exact library setup and platform-specific installer commands. [Original workflow](https://github.com/tharunekam/math-work/blob/1de3b9d5b40d34f798f14b13676ce8855e0b0d0b/.github/workflows/w389-planar-seventeen.yml)
