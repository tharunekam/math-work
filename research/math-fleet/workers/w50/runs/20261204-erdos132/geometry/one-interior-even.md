# One site outside the diameter endpoints, even cardinality

Let A be a finite set of n distinct Euclidean planar points. A distance is rare if its unordered multiplicity belongs to [1,n]. Suppose exactly one point y is not an endpoint of a diameter of A. If n is even and n ≥ 6, then A has at least two rare distances.

The result uses only ordinary Euclidean distances. No residue-field, matching, algebraicity, or generic-position condition is imposed. The six-point case also follows from the independently checked finite range in this run. The argument below proves every even n ≥ 8 at once.

## Degrees on the diameter endpoints

Write D for the diameter and V for its endpoints. If a belongs to V, then at most two points of V lie at any fixed distance r strictly between 0 and D from a. To see this, choose a diameter mate a' and take a as origin with a'=(D,0). Any other site z has positive first coordinate since |z−a'|²≤D² implies 2D z₁≥|z|²>0. Three points b,c,e on the r-circle all belong to its open right semicircle. Their second coordinates are distinct; label them in strictly increasing order. The open segment be meets the horizontal line through c at p. Strict convexity gives |p|<r, and p and c have the same second coordinate and positive first coordinates. Therefore p₁<c₁. For every other site z≠a, c·z>p·z≥min(b·z,e·z). Equality of their norms gives |c−z|²<max(|b−z|²,|e−z|²)≤D². Also |c−a|=r<D. Thus c has no diameter mate, contrary to c∈V.

## The degree and pair budgets

Write |V|=2m+1, n=2m+2. Suppose D is the only rare distance. The Hopf–Pannwitz theorem supplies its rarity. Let k be the number of non-diameter distances, each of multiplicity at least 2m+3. There are at least m+1 diameters, as they cover all 2m+1 points of V. Were k≥m, there would be at least m(2m+3)+(m+1)=2m²+4m+1 pairs. This exceeds the actual (m+1)(2m+1)=2m²+3m+1. Hence k≤m−1.

Each vertex of V has 2m other vertices of V. At most 2k of these incidences use non-diameter distances, so each vertex has diameter degree at least two. The diameter graph on V has at most |V| edges by Hopf–Pannwitz. Its average degree is at most two, forcing equality at every vertex. It follows that k=m−1 and that every vertex of V has exactly two neighbors of each of its m distance labels, including D. In particular every such label has exactly |V| unordered edges within V.

## Equal moments and the exceptional point

Let o be the centroid of V. The sum over w∈V of |v−w|² is the same at every v∈V because the distance histograms are identical. The identity
```
Σ_w |v−w|² = |V| |v−o|² + Σ_w |w−o|²
```
places all of V on a single circle centered at o, with positive radius. If y≠o, each circle of positive radius centered at y meets that circle in at most two points. No point of V has distance D from y. Thus the k non-diameter radii from y can cover at most 2k = 2m−2 points, fewer than |V|=2m+1.

If y=o and m≥3, all pairs from y have one common distance. At least two non-diameter labels occur in V since k=m−1≥2. One of those labels receives no new pair from y, so its multiplicity is exactly |V|<n. Together with D this gives two rare distances, completing the contradiction.

## Verification status

This is a mathematical proof of this family. The earlier stock Lean receipt for five through ten points covers the outstanding base n=6. The full higher-cardinality family is awaiting a complete Lean assembly. The independent multiplicity-of-radius observation came from the stable F25 investigation and is used here without its arithmetic hypotheses.
