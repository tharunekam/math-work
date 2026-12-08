# Simultaneous two-hue gap constraints for marked segments and every occupied digit

Assume at least eight occupied digits so that every norm bank is present. Mark m digits containing congruent segments, and consider a cross budget C. The next conditions test marks against both one another and all the other possible occupied digits. Segment vectors may be freely oriented up to sign. After scaling simple residue units, all marks have one common norm represented by either 1 or 2. Thus each has three possible projective vectors in the model x²+2y². This uses only that the physical segments have the same true length.

For two marked digits let d be their displacement and let a,b be its residue scalar products with their leading segment vectors. The cross differences have tags ±a±b up to one common base term and common nonzero factor. If both vanish the bank needs at least two actual hues: four equal physical distances would force the two distinct segment midpoints to coincide (or the nonparallel perpendicular equidistance axes would still give the same midpoint). As in CONGRUENT-SEGMENT-CROSS-BANKS.md, if exactly one is zero then two actual hues are impossible. The leading-equal pairs would force perpendicular equal segment directions physically, contradicted by stable torsion at five. If neither vanishes, at least the number of distinct tags is needed. The optional diameter-specific additional three-hue direction test is unnecessary for the bounds below.

For a marked digit i and a further digit at displacement d, a one-hue bank requires the scalar product of d with its marked vector to vanish. In a two-hue bank, if this product is nonzero, the first graded difference of the two actual squared values is its unsigned value up to the same nonzero common factor. Thus in any one bank all nonzero products have the same unsigned type {±1} or {±2}. If a two-hue bank already contains a marked pair, both products at that pair vanish. Its two actual values have difference strictly deeper than the first graded segment scale. In that entire bank all scalar products at any mark's other incident occupied digit must therefore vanish as well.

Run `node congruent-segment-occupied-support.mjs 7 9 generic` and `node congruent-segment-occupied-support.mjs 5 8 generic`. For each of the normalized mark subsets, enumerate all positive bank portfolios summing to C, both choices of common norm, the possible gap types and every assignment of the three projective vectors. Keep every other residue digit satisfying all requirements to the marks, allowing complete freedom between unmarked digits. Therefore the resulting cardinalities are upper bounds, irrespective of the true number of sites in an unmarked digit.

| Cross budget | Number of marks | Largest support allowed by the tests |
|---:|---:|---:|
|8|4|8|
|8|5|5|
|9|4|15|
|9|5|15|
|9|6|7|
|9|7|7|

Since all four banks occur automatically by eight occupied digits, the last two entries mean that six marked congruent segments on eight or more occupied digits require at least ten cross colours. Five marked segments on eight or more need nine, and four marked segments on sixteen or more need ten.

For a repeated 26-site digit with ten total colours, the case with only one deep hue is excluded. An all-D three-site child could coexist only with singletons, requiring 24 child digits and at least ten true cross colours already. Otherwise every nontrivial child is a D pair. At most nine cross colours allow at most 21 child digits by the earlier 22-representative nine-hue cutoff. On 16–21 child digits there are ≥5 D-pairs, excluded by the new table. On at most fifteen child digits there are ≥11 D-pairs, which already require twelve cross hues by the marked-only census.