# Erdős 107, reduction H3.R1.H4.R1, step H1

The submission file will be `proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H1.lean`. The upstream parent is @paulogeyer's merged reduction #168722, blob `fed3527ea7c3182327813dc1d80cbc78b6fcfbeb`. It fixes seven signs on the sixteen ordered points.

1. Encode the ordered-packet rule, the forbidden monochromatic chains, failure of both joined-chain outcomes, and the seven signs in the literal order of the W40 geometric rule checker. Reuse the W93 rule soundness proofs and rebind each sign to the corresponding exact upstream hypothesis.
2. Search for an unsatisfiability trace. Restore the original literal ordering, trim its dependency graph, and replay the empty-clause derivation using both the positive-RUP checker and `lrat-check`. Keep the compiled Lean candidate separate from both external checks.
3. Render only the used geometric clauses and derived rows in the proof file. Check the unmodified upstream linter and 524,288-byte limit. Run the canonical Lean checker against the exact registered declaration, then recheck the identical source on the clean submission branch.

The W126 sibling has a different parent and different fixed signs. Its certificate is not used in this trace. W93 supplied the generic replay and geometric soundness arguments, and W40 supplied the original finite-clause rules. This worker owns the single registered step above.
