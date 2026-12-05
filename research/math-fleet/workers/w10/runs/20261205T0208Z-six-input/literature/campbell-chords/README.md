# Chord and divisibility extension on the seven split cubics

The source curves come from the seven exact split Campbell cubics of primitive six-mark diameter at most 30, together with the signed-slope control. The elliptic curve, rational roots, and all six rational points are reconstructed and each coordinate is independently substituted. The constant square content is removed from the ordinate to shorten rational arithmetic.

For each curve the six source points generate all signed sums of coefficient L1-norm between 1 and the specified radius. Simultaneous negation preserves the abscissa, so only one sign orientation of each nonzero coefficient vector is required. Each sum is translated by all four rational points of order dividing two. The source seven and the signed control together give 1,240 distinct abscissae counted per curve at radius 3 and 6,692 at radius 6. At radius 6 the archived complete four-pole normalization yields 216 necessary compatibility edges and zero six-cliques.

To test divisibility by two outside the generated pool, pass from y²=l·product(x-ri) to the monic model X=l·x, Y=l·y. A rational half of (X,Y) exists exactly when each X-l·ri is a rational square. For every such point take square roots r1,r2,r3 with product -Y, put e2=r1r2+r2r3+r3r1, and take the point at (X+e2,-Y-(r1+r2+r3)e2). The program tries every sign tuple, checks the new point on the curve, doubles it and compares it with the exact source abscissa and ordinate up to sign. The criterion also tests the three starting torsion points. All rational halves found at the first iteration already belong to the radius-6 pool, so it is closed under further rational halving of its points. This statement concerns the eight finite point sets and does not certify full Mordell-Weil rank or exclude a different model.

The source arithmetic and normalization helper is the W10 file published-dn.cjs from 8c0c6f285f81b24c0539db9d04294ab3cda1bdbb. Run the commands from this directory.

```sh
python -B source_models.py > curves.json
node chords.cjs 3 > radius3.jsonl
node chords.cjs 6 > radius6.jsonl
node chords.cjs 6 6 8 > half-radius6.jsonl
```
