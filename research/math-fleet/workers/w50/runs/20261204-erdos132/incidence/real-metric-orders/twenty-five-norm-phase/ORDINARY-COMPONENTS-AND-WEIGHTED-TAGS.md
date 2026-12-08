# Weighted crowded tags in a nonmedian bank

Use the hypotheses of NONMEDIAN-TRIANGLE-TAG-BOUND.md: one coarse coset contains all colours of a nonmedian norm bank, a marked pair uses all five tags, and at least six true colours each have multiplicity at least L=n+1. Some tag c contains at least two true colours. Place weights 2,0,1,1,0 successively on the five tags starting at c, where the step is the common nonmedian projection spacing of the marked triangles. The total demand is at least (2·2+1+1)L=6L. The cyclic order can be reversed.

Normalize each triangle's first-order projection to T={−1,0,1}. A rhombus has either the multiset A={−1,0,0,1} or B={−2,−1,0,1} up to translation and sign. Every pair can have its own arbitrary tag shift. For each two types the maximum weighted sum over the two signs and five shifts is

| Left / right | T | A | B | Arbitrary point |
|---|---:|---:|---:|---:|
| T | 8 | 10 | 10 | 3 |
| A | 10 | 14 | 13 | 4 |
| B | 10 | 13 | 14 | 4 |

These entries are direct sums of w(c+x−y) over x,y, maximized over c in F5. The attached executable enumerates the table. A pair with no marked endpoint contributes at most twice its full mass. If E_TT, E_TR, E_RR count the marked pairs and F is unmarked-to-unmarked edge mass, the necessary condition in raw bank mass W becomes

    W − E_TT − 2 E_TR − 2 E_RR + F ≥ 6L.

All terms refer to one bank. Unmarked points need not share the projections of any marked geometry. The bound holds under every allowed choice of rhombus alignment, so alignment bonuses from the separate single-tag estimate continue to be independent necessary conditions. The joint cap does not assume six colours when some five-colour realization remains possible. dense-calibrated-shape-grade.mjs only applies it when an independent six-colour lower bound and the single-coset hypotheses both hold.

# Ordinary five-colour component orientations

Normalize a marked short triangle to the axial vertices (0,0),(1,0),(0,1), with Q=x²+xy+y². The adjacent marked rhombus supplies one of the previously enumerated 72 one-parameter ordinary charts. For each of the 48 exceptional negative-valuation parameter values across charts also recompute the pins from their ordered triples of radii numerically in exact integral arithmetic. For a source rhombus with fourth vertex (1,1), the fourth squared radius is the sum of radii from (1,0) and (0,1), minus the radius from (0,0), plus 1. The audit includes roots where that extra condition could change. The resulting joint-frequency lists, up to relabeling, have multiplicities 24,48,48. Every chart has a hue occurring at most once in each TT,TR,T1,T2-short and each R1,R2,R3 pair, and at most twice in each T2,T3 pair.

For each chart, every point in a given neighbor digit has the same parameter slope on the generic branches. Check every three- or four-element subset whose internal squared distances make it a marked triangle or rhombus. In each such case the normalized short-vector differences are integral axial unit directions. This is explicitly verified, including all exceptional parameters. Consequently orientations propagate along a connected marked component: every source triangle has one of the two equilateral orientations, and every rhombus has one of three long-axis orientations relative to a common exact short-edge frame.

The ordered residue displacement is the leading parameter coefficient of a pin on a generic chart. At an exceptional parameter it is the reduced numerator after using a single common denominator for that chart. In both cases the axial embedding sends (a,b) to (a+3b,b) in F25 with j²=−2. Allow both conjugations and every scalar carrying the actual residue norm h to the chart norm. For each input orientation and each residue displacement, retain the set of orientations of actual target shapes in that digit. The six raw chart tables occur 8,16,16,16,16,48 times. They are reciprocal on reversed directed edges. Up to global relabeling of the two triangle orientations and three rhombus orientations only two tables per norm remain. The solver independently permits a choice of table for each component, enforces it on every edge, and checks for a compatible assignment using propagation and finite branching. Permitting independent chart choices across components weakens the exclusion safely.

Replays:

    node audit-ordinary-five-weighted-cuts.mjs
    node audit-ordinary-five-component-contacts.mjs
    node nonmedian-weighted-tag-cuts.mjs

All conclusions here assume the normalized stable F25 chart and its marked-frame hypotheses. These are exact finite computations and ordinary mathematical reductions. A Lean proof of the full reduction is outstanding.
