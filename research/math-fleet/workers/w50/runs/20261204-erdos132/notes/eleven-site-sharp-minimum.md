# The sharp eleven-site minimum

For a planar set of eleven points, a positive distance is rare if its unordered-pair multiplicity is between one and eleven inclusive. The minimum number of such distances is exactly two.

## Lower bound

Any ten-point subset already determines at least five distances, so does the eleven-point set. If it has at least six distances and at most one rare distance, at least five distances occur on twelve or more unordered pairs apiece. This requires at least sixty of the available fifty-five pairs. It remains to consider eleven-point five-distance sets.

Xianglin Wei's classification gives exactly four similarity classes. Its independent rederivation also identifies them as the regular hendecagon and three pieces of the triangular lattice. To identify the lattice classes without appealing to their drawings, take the twelve axial coordinates
\[
(0,0),(1,0),(2,0),(-1,1),(0,1),(1,1),(2,1),(-1,2),(0,2),(1,2),(-1,3),(0,3)
\]
with squared length \(u^2+uv+v^2\). Deleting one of the three sites below gives inequivalent sets with five distances. Counting the 55 unordered differences gives the following multiplicities in increasing order of length.

| Representative | Multiplicities | Rare lengths |
| --- | --- | ---: |
| Delete \((0,0)\) | 21, 13, 10, 9, 2 | 3 |
| Delete \((1,0)\) | 20, 12, 10, 10, 3 | 3 |
| Delete \((0,1)\) | 18, 12, 10, 12, 3 | 2 |
| Regular hendecagon | 11, 11, 11, 11, 11 | 5 |

The five squared lattice lengths are \(1,3,4,7,9\). In the hendecagon each of the five possible cyclic step sizes determines eleven distinct unordered pairs and a different length. Similarities preserve multiplicities in increasing order, so these four distinct rows exhaust the four classes. In the third row the rare lengths are two and three. This proves both bounds.

## Sources and formal status

X. Wei, *Classification of Eleven-Point Five-Distance Sets in the Plane*, Ars Combinatoria 102 (2011), 505–515. https://combinatorialpress.com/ars-articles/volume-102-ars-articles/classification-of-eleven-point-five-distance-sets-in-the-plane/

An independent exact classification is recorded in *The Largest Planar Seven-Distance Sets*, section on eleven- to thirteen-point few-distance sets. https://hexagonmath.org/pdf/2610.00534v2#page=17

The separate maximal-root computation in this directory checks the lower bound directly and eliminates every candidate in all 165 roots. The proof from Wei's theorem is a conventional mathematical proof. Neither a literature citation nor a numerical replay is a Lean axiom. Full physical kernel verification of the eleven-site lower bound requires its own certificate bridge.
