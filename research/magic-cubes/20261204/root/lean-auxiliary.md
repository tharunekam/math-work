# Exact Lean scope

CubeGridReduction.lean is a standalone auxiliary Lean 4.33.1 development.
It proves that the specified permutation of nine cells gives the
semi-magic line equalities exactly when the four additive rectangle
identities hold. The permutation is invertible and preserves all nine
positivity and distinctness conditions. It also proves that a third
column for a given six-entry strip is equivalent to two explicit cube
equalities, and certifies the second Picard and new rank-eleven strips
directly by kernel reduction.

The four axiom audits and exact checker command are in
lean-CubeGridReduction-receipt.json. The two concrete strip proofs
use **no axioms**. The general equivalence uses only the ordinary
Lean axioms propext, Classical.choice and Quot.sound. This is a
checked auxiliary source; it is not an OMA.solution, OMA.disproof, or
claimed official checker receipt for the original open problem.

CubeGridFinThree.lean connects the permutation on Fin 3 × Fin 3 to the
upstream statement. The left-hand proposition of explicit_iff_additive was
extracted verbatim from the pinned original source blob
444082c9ca8ea7ebb032ea5c08f33415b99dc784. Its checker exited zero with
empty stderr; #print axioms lists only propext, Classical.choice and
Quot.sound. See lean-statement-fidelity.json and
lean-CubeGridFinThree-receipt.json. The theorem is a logical equivalence,
not a proof of either existential statement.
