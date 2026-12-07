# Rigidity of 40-point arc extensions

Any 2-(66,6,1) design containing the specified thirteen core blocks on 26 points is equivalent to a family of **40 pairwise one-intersecting perfect matchings** in a graph on 26 vertices. For each of the three classical 66-point designs, **ten specified matchings already force the other thirty**. The new design, if any, can use any incidence structure on its 40 outside points. Only the core and the ten indicated matchings are prescribed.

## The matching correspondence

Start with an STS(13) and identify the 26 core points with its triples. For each of its 13 points, form the six-block consisting of the six triples through it. The thirteen resulting blocks cover every pair of core points whose triples intersect. Two triples in an STS intersect in at most one point. The graph D on the 26 triples joins disjoint triples and has degree 10 and 130 edges.

In any extension to 66 points, a core point needs ten additional blocks, as there are thirteen through that point and three are already present. For each of the remaining 130 blocks let s denote its number of core points. Counting point and uncovered pair incidences gives the sums of s and of s(s−1)/2 as 260 and 130. Hence the sum of (s−2)² is zero. Every remaining block has exactly two core points and four outside points, and each edge of D indexes exactly one such block.

For each outside point x, the incident edges of D form a perfect matching M(x), since every core point must occur exactly once alongside x. Distinct outside points have one common block and their matchings have exactly one common edge. Conversely suppose there are t distinct pairwise one-intersecting perfect matchings of D. Write r(e) for the multiplicity of its edge e. Then

    sum r(e) = 13t,            sum r(e)(r(e)−1) = t(t−1),
    sum (r(e)−t/10)² = 3t(40−t)/10.

This forces t≤40. At equality, every r(e) is four and the design is recovered by adjoining those four matching labels to the two endpoints of each edge. Every internal pair, mixed pair and external pair then occurs exactly once. This argument does not assume any automorphisms or a pre-existing geometry on the outside points.

The exact numbers of perfect matchings of D are 79,015,168 for the noncyclic STS(13) and 79,058,048 for the cyclic type. The verifier enumerates recursively by pairing the least remaining vertex with each available neighbor, memoizing the remaining vertex mask.

## Ten specified outside points determine the rest

Use the thirteen core blocks and the catalogue labellings from the parent directory. In catalogue 1 fix the matchings at the outside points 32, 34, 41, 42, 45, 47, 54, 55, 58, 60. In catalogues 2 and 3 use points 36, 38, 41, 42, 49, 51, 54, 55, 62, 64. Each named outside point prescribes a full 13-edge matching of the internal graph.

| Classical catalogue | Individually compatible matchings | One-intersection pairs | Clique search nodes | 30-matching completions |
|---|---:|---:|---:|---:|
| 1 | 2,507 | 1,066,865 | 529,582 | 1 |
| 2 | 2,469 | 1,033,496 | 466,694 | 1 |
| 3 | 2,390 | 968,407 | 378,402 | 1 |

The exact-cover search uses 26 internal vertex columns and ten prescribed matching columns. Each candidate edge covers its two endpoints and one column for every prescribed matching that contains it. An exact cover is precisely an eligible new matching. The second stage joins two candidates when their intersection has cardinality one. At each search node a greedy partition into independent sets bounds the clique size of the remaining graph. Each surviving 30-clique equals the thirty existing outside matchings as an unordered set. The only freedom in representing the resulting labelled design is a permutation of the thirty remaining outside labels. The machine receipt also records the 11-, 12- and 13-prescribed calculations. Run `node matching-extension.mjs`.

## Eight projective matching classes

Within the projective assignment construction of the parent README, a second exact enumeration allows changes supported on any eight of its thirteen classes. The group of order 39 reduces the eight-class supports to 33 orbits. Properly edge-colouring every fibre graph and enforcing orthogonality on common edges eliminates every nonoriginal assignment.

| Classical catalogue | Labelled alternate assignments | Assignment orbits | An uncolourable fibre | Eliminated by orthogonality |
|---|---:|---:|---:|---:|
| 1 | 113,360 | 2,924 | 103 | 2,821 |
| 2 | 537,498 | 13,802 | 569 | 13,233 |
| 3 | 452,088 | 11,624 | 447 | 11,177 |

The last column includes necessary pair compatibility checks after pruning earlier coordinate domains. The domains were empty before any final thirteen-coordinate solution search was needed. The labelled total over all three catalogues is 1,102,946. Run `node eight-classes.mjs`. Both checking programs use only standard Node.js. The known core and maximal-arc constructions are credited and linked in the parent README. The arguments constrain prospective point pencils in MO-460505; the full 133-point incidence problem remains open in this work.

## Every eleven points of a listed projective subplane suffice

For each of the three catalogues, fix any eleven of the thirteen points in any of the thirteen projective subplanes of its outside design. Their matchings uniquely determine all 29 other matchings. There are 1,014 labelled choices in each catalogue and 26 orbits. The exhaustive clique stage visits 112,311, 84,565 and 51,270 nodes, respectively. Each search returns precisely the original 29 matchings. Run `node plane-eleven.mjs` for the full row-by-row receipt.

Consequently a different extension with the same labelled 26-point core must discard **at least nine of its forty original outside matchings**, and **at least twelve if it keeps the central outside matching**. Indeed every one of the thirteen subplanes must lose three or more matchings. These planes share one central outside point. The other 39 points fall into thirteen triples, with the four triples on each plane giving the thirteen lines of PG(2,3). Write a weight from 0 to 3 on each triple to count its discarded matchings. When the central matching stays, every projective line needs weight at least three; the smallest total weight is twelve. When it is discarded, every line needs weight at least two; the minimum is eight, plus the centre. The checker enumerates the finite weight profiles immediately below and at both minima. Repetition of a projective line yields profiles of weights eight and twelve, so the bounds are exact for this necessary covering condition.
