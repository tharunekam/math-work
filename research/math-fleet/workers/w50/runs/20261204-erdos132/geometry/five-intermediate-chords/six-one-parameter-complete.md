# Complete one-parameter six-chord calculation

Under the standing six-concyclic and four-collinear reductions, no counterexample of size at least 17 can realize one of the eight one-parameter six-chord angular models for five pins. All zero-parameter models were closed previously. The two remaining two-parameter models force both phases to be algebraic; their isolated configurations remain open.

For a phase away from the explicitly enumerated torsion exceptions, an observer off the pin bisectors has five distinct spokes of which at least three must be old. The three difference equations reduce to the signed Cramer coordinates and the remaining norm equality. On a bisector with at least four projection levels, use two distinct old spokes to determine the axial coordinate. Each axis with fewer levels contributes at most three sites. When grading finely, charge the common center to these lines and omit it from the calibrated pool. Polynomial gcd subdivision retains possible common angular roots, including simultaneous roots of different observer equations.

| Angular terminal | Number of original supports | Additional calculation |
| ---: | ---: | --- |
| 4 | 570 | The circle contains a square and one moving pin. Eight critical quadratic factors reconstruct the same rational 3-4-5 directions up to square symmetry. Every full calibrated bank has order at most 11. |
| 5 | 989 | At most 12 calibrated sites and one exceptional line. |
| 9 | 970 | At most 12 calibrated sites and one exceptional line. |
| 10 | 983 | At most 12 calibrated sites and one exceptional line. |
| 11 | 778 | At most 12 calibrated sites and one exceptional line. |
| 12 | 1,041 | At most 12 calibrated sites and one exceptional line. |
| 15 | 902 | Every ordinary support has calibrated maximum at most 8. The ten generic coordinates are checked jointly below. |
| 17 | 639 | Four critical quadratic factors give rational directions with cosine and sine of absolute values 3/5 and 4/5. All four full calibrated banks have order at most 13. |

In terminal 15 a board reaching 17 would need at least nine of ten generic observer coordinates when no nongeneric record is present. Enumerate their ten nine-element subsets. Each has nine distinct rational-function distances. A specialization allowing only eight must equate a pair. Pairs of different named old chords cannot coincide on this stratum. After removing the angular degeneracies there are six nonconstant support polynomials, with six terminal atoms. Their largest compatible generic subconfiguration has seven sites including the five pins. The positive-dimensional part and all zero-dimensional exceptions in this joint generic test are therefore excluded.

The exceptional factors removed during the construction of angular coordinates are also accounted for. For width w and phase order h, inspect every root of z^(h d)=1 for 1≤d≤2w in the original phase, with the corresponding square-root convention in the joint calculation. After removing repeated pins and leaving the exactly-six-chord stratum, there are 17 dihedral host representatives of orders 12, 13, and 14. Their full point banks have order at most 11. With five old chords, the same calculation yields 14 singular representatives of orders 10 through 12, with calibrated bound plus three times the number of uncalibrated bisectors at most 15. With four, both isolated octagon mark sets have upper bound 16 by the full four-chord pencil grade.

The data are in `six-continuous/`, `six-singular.json`, `five-singular.json`, and `four-singular/`. The pairwise palette proof for the two-parameter families is in `six-two-parameter-rank-zero.md`. All orders and incidence bounds here are ordinary exact results, distinct from a kernel verification of the unrestricted Erdős theorem.
