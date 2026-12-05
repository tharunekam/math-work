# Three compatible pairs of triangles with no simultaneous completion

This 406-line partial Steiner system on 133 points contains the eight prescribed signed external planes and nine complete rooted planes. Every triangle can separately be extended to a full thirteen-point Steiner plane on the same 133 points. For three particular seeds, **each two-seed choice also has an explicit simultaneous extension retaining all 406 lines, but there is no extension in which all three seeds generate thirteen-point planes.** The nine rooted fillings in this packet differ from those in ../eight-planes-individually-completable/.

Let A, B and C be the closures of seeds (1,5,52), (2,7,15), and (6,15,37) in this table. They have 6, 11 and 10 points. A and B already share {15,79,108}, and their joint closure has at least fourteen points. Accordingly their required full planes must be distinct. Two different planes sharing three points must share exactly the line on those points, since three noncollinear points generate a unique plane. Hence {15,79,108} must be a physical line. The same argument on B and C forces {15,53,79}, which gives a different third point on the pair {15,79}.

| Requested pair of seeds | Common physical line in the supplied extension |
|---|---|
| A and B | 15, 79, 108 |
| B and C | 15, 53, 79 |
| A and C | 15, 48, 79 |

witnesses.json gives both complete 26-line planes for each pair choice. Run `node verify.mjs` to check all 156 displayed line entries, verify unique third points after adjoining each pair of planes to the 406 lines, and reproduce the compulsory incompatible lines in a simultaneous completion.

## Scope of the other finite tests

Run `node ../eight-planes-individually-completable/verify.mjs collective` for the exhaustive single-triangle and actual-ambient-label extension certificates. Exactly the seventeen named planes are generated thirteen-point sets; no individual hull exceeds thirteen. Run `node constraints.mjs` to reconstruct the 28,476 maximal candidate plane sets forced by a current line and an exterior point. Any two distinct maximal candidates meet in at most three points, and any three-point intersection is either an already assigned line or an unresolved triple. The separate Steiner embedding domains leave at least two options at every unassigned pair, with 258,412 surviving possible new physical triples. There are twenty-two unresolved common triples in distinct candidate planes whose joint hull already exceeds thirteen, hence each would have to become a physical line. The two lines in the proof above are among them.

The three-seed contradiction is for these exact signed fillings. The independent eight-plane bare skeleton and other choices of rooted charts are distinct extension problems.
