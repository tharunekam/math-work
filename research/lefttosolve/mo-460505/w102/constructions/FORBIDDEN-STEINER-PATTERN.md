# A 189-point forbidden configuration for uniform Steiner triangle hulls

An explicit partial Steiner triple system with 189 points and 219 prescribed lines admits no injective line-preserving embedding into a Steiner triple system where every noncollinear triangle generates the same finite number **m of points with 10 ≤ m ≤ 188**. The target may have any number of points. It needs no group action. [Incidence diagram](forbidden-steiner-pattern.json)

In a Steiner triple system, any two points of a known line force its third point into a closed set. A known third point different from the proposed third vertex certifies that a triangle is noncollinear. Two planes of size m sharing a noncollinear triple must coincide, since the hull of that triple has size m and lies in both.

The diagram supplies nine triples of candidate planes A, B, C. In each case the prescribed joins from A and B individually generate six known points, and C generates seven. If A and B lie in one plane, that plane contains 18 points by the known joins on their union. Among these lie three certified noncollinear points of C. The common plane therefore contains all of C. Closing this enlarged set under the 219 prescribed lines produces **all 189 named points**. This is impossible when m < 189. Hence A and B lie in distinct planes. Their three specified common points must be collinear, yielding one new line in each of the nine cases.

After adding these nine inferred lines, every one of the 36 pairs in a distinguished nine-point set has its third point inside the set. A certified noncollinear triangle in this set has hull size at most nine, contradicting m > 9. This proves the nonembedding statement.

The construction uses translates of thirteen line triples in a six-dimensional ternary vector space. The proof checks only the 219 abstract incidences and point distinctness. Passing the JSON directly to the following command avoids all vector arithmetic in the proof check.

```sh
python3 forbidden-steiner-pattern.py --read forbidden-steiner-pattern.json
```

The diagram SHA-256 is `55d7d90d4e688fb92ba916df5cbf29a1f86d3f0e676a3f3b4011ff7892c567d0`. The original sample-227 prescription contains the diagram and asks for m = 27. The unrestricted existence problem allows a space that avoids these prescribed incidences. [Verifier and construction](forbidden-steiner-pattern.py) · [Sample-227 proof](SAMPLE-227-BARE.md)
