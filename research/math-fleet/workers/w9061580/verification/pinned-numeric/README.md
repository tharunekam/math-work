# Pinned Lean numerical replay

Lean 4.33.1 executed the numeric resolution replay for all 5,484 learned clauses and returned the two zero masks of the empty clause. It also elaborated the semantic translation and the generic verifier and printed their axioms. The exact compiler output includes two unused-simp-argument warnings. The projection script documents the substitution of the canonical H1 into an import-Std harness. Its hard-coded paths describe the research environment.

The command was `timeout 240 lean -j1 -M 5000 -s 131072 NumericEval.lean`, with exit code 0. The following separate attempt to check the full projected equality by kernel reduction terminated. The stock imported-target verdict is tracked separately.
