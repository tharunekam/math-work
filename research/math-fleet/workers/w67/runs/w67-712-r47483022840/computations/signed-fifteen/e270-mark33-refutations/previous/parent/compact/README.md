# Additional grouped E270 exclusions

The exact grouped CNFs for multiset 110, 112 and 136 have independent RUP certificates. Unused intermediate lemmas were removed by backward tracing the reason for every propagated literal from the final contradiction. `node replay.cjs` rebuilds the three exact models and checks the reduced proofs, independently of the SAT engine. Their original proofs had 337, 7,318 and 18,094 clauses. The compact certificates retain 255, 5,229 and 12,543 clauses. The exact original models and earlier verifier are immutable subtrees.
