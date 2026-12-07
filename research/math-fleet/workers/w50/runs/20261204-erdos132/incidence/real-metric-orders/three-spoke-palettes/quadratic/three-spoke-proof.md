# A three-neighbour proof for the quadratic palette

Use doubled squared distances, so the five allowed values in ℤ[√3] are d₋=2−√3, 1, 2, d₊=2+√3 and 6. Fix d=d₋ or d=d₊. If every site has at most two d-neighbours, the ordered pair count is at most twice the site count. Otherwise take three distinct d-neighbours of one site. Let t,u,v denote the three mutual doubled squares among those neighbours. Twice their radial Gram matrix has diagonal 2d and off-diagonals A=2d−t, B=2d−u, C=2d−v. Its determinant vanishes in the plane, so

```
(2d)^3 + 2ABC − 2d(A²+B²+C²) = 0.
```

Of the 35 unordered triples of palette entries, direct integer-pair arithmetic leaves exactly {d,1,1}. This statement holds separately for d₋ and d₊; it does not assume field conjugation preserves physical realizability. Two of the three neighbours and the original site therefore form an equilateral d-triangle.

Compute the possible spoke profiles to only those three equilateral anchors using the two-dimensional Gram form detailed in proof.md. Each of the two pools contains nine points, and each entire target graph has six edges. It consists of a triangle with one leaf at each vertex and three isolated sites. Orient the triangle cyclically, and point each leaf towards its attachment. Every site has at most one outgoing edge. The same bound holds on every induced subgraph, whether or not all nine profiles coexist. This gives at most |A| unordered d-pairs and closes the physical implication with just two small lists of six arrows. No full clique enumeration, noncollinear selection or collinear fallback is needed in this local argument.

`three-spoke-test.mjs` recomputes both determinant tests from scratch. `QuadLocal.lean` states the actual OMA unordered frequency conclusion, using the two six-arrow certificates. Its Lean verdict must be read from a stock check of the immutable source. The independent general enumerator and the three-template classification provide separate arithmetic replays.
