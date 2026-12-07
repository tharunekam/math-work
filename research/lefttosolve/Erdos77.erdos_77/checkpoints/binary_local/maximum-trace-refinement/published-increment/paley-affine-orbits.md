# All maximal old cores of the Paley 17 coloring

An exhaustive calculation over all 131,072 subsets checks the 136 monochromatic triangles. Precisely 1,854 vertex sets contain none, and 476 are maximal under adding a vertex. The invertible affine maps x ↦ ax+b modulo 17 give three disjoint orbits of maximal sets. Multiplication by a square preserves both colors and multiplication by a nonsquare interchanges them. The condition that all three edges have equal colors is preserved in either case.

| Core representative | Orbit size | Single-list quotient |
| --- | ---: | --- |
| 0, 1, 3, 4 | 136 | Five mutually distinguishable labels |
| 0, 1, 4, 5 | 68 | Six mutually distinguishable labels |
| 0, 1, 3, 7, 8 | 272 | A five-cycle and two isolated labels |

For the first representative, old witness indices 0, 1, 2, 4, 5 cover all thirteen outsiders. The outside vertices 9, 6, 8, 7, 12 in that order each belong to precisely their stated index among all six old witnesses. For the second representative, all six witnesses cover its thirteen outsiders and outside vertices 16, 8, 10, 7, 14, 6 have the six singleton witness incidences. For each outsider choose one covering index. Two words with the same index word share an old witness product, so at most one can be selected at list size one. Conversely, all words on the selected singleton vertices can be included. The resulting maxima in s coordinates are exactly 5^s and 6^s respectively.

For the third representative the separately kernel-verified quotient has the pentagon and two isolated labels. Its one-coordinate maximum is 4, and its two-coordinate maximum is 17. The familiar Lovász pentagon bound and Cartesian coding construction give the single-list exponential limit 2+√5, as described in the separate note.

The adjacent deterministic JavaScript program and its checked JSON capture orbit enumeration, the exact covers and the singleton witnesses. Their finite enumeration is independent of the pending all-dimension Lean proof.
