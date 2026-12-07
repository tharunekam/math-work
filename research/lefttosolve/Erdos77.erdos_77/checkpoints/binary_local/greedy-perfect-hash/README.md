# Conditional expectation for five-perfect hashing

The source assigns the rows of a five-symbol column one at a time. Each distinct-row cylinder contributes weight 1 for a fresh row, 5 for the requested symbol, and 0 for a conflict. Revealing a fresh row preserves the average of the five scores. Greedily choosing a maximum therefore completes a column whose aggregate score is at least its starting score.

The three theorem scripts and their axiom audits are staged for Lean 4.33.1. The worker lost its native executor before this source had a compiler verdict. The original independently verified finite first-moment theorem is in RamseyPaleyPerfectHashExistence.lean. The next step for this alternate proof is the count of the 120 permutations, then iteration of the 601/625 uncovered fraction. The Erdős 77 limit remains open.
