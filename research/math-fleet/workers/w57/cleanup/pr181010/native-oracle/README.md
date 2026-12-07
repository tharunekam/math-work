# Native Alspach finite-certificate replay

The candidate has SHA256 `d6b8281555b343f11230069207c79890082fc31055cad17f563619415df4f525`. The independent checker uses Lean 4.33.1 at commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` with `Init.Prelude`. See `partial-receipt.json` for the exact scope of the observed results.

`Oracle.lean` interprets each original nonnegative integer in base 32, reduces its digits modulo the graph order, and visits exactly the number of digits prescribed by the signature. A vertex bitset rules out repetitions within each cycle. An edge bitset starts with all unordered vertex pairs outside the perfect matching of consecutive vertices. The recursion removes every traversed edge including each closing edge. It succeeds only when every word and length has been consumed and the final edge bitset is zero.

`Keys.lean` separately enumerates the ancestor-list parameters and computes the permitted pentagon multiplicities from the edge budget. The three checked statements compare that enumeration with the signatures parsed from the candidate, in order. Their four-field encoding uses radix 128. Every field in these three finite enumerations is below 128.

The `checked/` files preserve the independent inputs whose successful output was observed. The `receipts/` files preserve the clean execution environment probe and complete per-file records. The immutable negative-control rerun proves false for a repeated vertex, a forbidden matching edge, a duplicate cycle, a missing cycle and an extra cycle. The deliberately incorrect positive assertion was also rejected. The three enumeration outcomes are in the partial receipt. The local execution host disconnected during the larger run.

Generate eight-row files with the original integer inputs and names.

```sh
python3 generate.py ../proofs/AlspachConjecture.alspach_conjecture.R1.H3.R1.H4.R1.H2.R1.H2.lean generated
```

With the pinned Lean installation, check any generated file as follows. Each accepted assertion prints its transitive axiom report.

```sh
lean -j1 -M512 -DmaxHeartbeats=8000000 -DmaxRecDepth=25000 generated/order22_case000.lean
```

To reproduce the exact files in `checked/`, add `--original --group 1` to the generation command. The default generated files set the native exponentiation threshold to 1024 to accelerate evaluation of graph bitsets.

On Linux with a restricted disk budget, the portable `bootstrap.py` runner obtains the pinned frontend and the four pieces of `Init.Prelude` directly from the official Lean release, validates the release members, and runs the inputs one at a time. This reconstructs the selective loading used for the original run. The remaining source and kernel work for the full `OMA.solution` declaration is tracked by the separate upstream checker workflow.

```sh
mkdir -p scratch receipts-replay
python3 bootstrap.py --temp-parent scratch --receipts receipts-replay generated/*.lean
```

The deliberately false positive assertion should exit 1 with a type mismatch. All correctly asserted files should exit 0. A successful finite replay checks the cycle tables and signature enumeration. The upstream workflow separately checks the graph-theoretic transfer, exact reduction signature, object dependencies and transitive axioms of `OMA.solution`.
