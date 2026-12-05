# Proper-subset and sibling tests for W138

Each single-vertex deletion from the sixteen-point problem admits a packet-consistent orientation satisfying all surviving pins, with a false 5-set, no true 5-set, no false 6-set, and neither required joined pair. This rules out a refutation obtained by discarding one or more vertices and restricting the original pin constraints. A smaller restriction could lose its false 5-set; the geometric UNSAT solver premise used by the bridge deliberately omits this positive hypothesis.

The last four rows keep all sixteen vertices and all seven W138 pins. Each satisfies the three monochromatic-set assumptions, and together they realize all four possible pairs of signs at (3,4,5) and (7,9,10). The antecedents of R2.H1 do not imply the signs of any single alternate R1 subcase. These four rows are consistent with the required joined conclusion.

The orientations are supplied in lexicographic triple order, most significant bit first, with the stated bit length. Run `python3 -I check_models.py` beside `models.json`. The verifier enumerates every increasing quadruple, every 3-, 4-, 5- and 6-set, and every endpoint pair. No SAT solver is needed for verification. Model search used CaDiCaL on the W93 geometric clauses with W138's new signs.
