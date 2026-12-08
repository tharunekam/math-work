# Thirty-six extras with nine inner colours, small root 2–5 and middle root at least 10

The following nine triples at n=39 have no one-rare realization on nine inner hues. `node thirty-six-nine-colour-three-parent.mjs` grades every nonuniform common scale. At the least valuation of an inner difference, split each of the three roots simultaneously. The top ordinary part has c colours and the deeper part k=9−c, including the global D. The nine-colour parent bounds and exact small spectra are those of THIRTY-FIVE-TWO-LARGE-ROOTS.md, with the small group's full partitions included. This proof separately accounts for the uniform k=0 case.

|Root weights|D cap|Scalar joint partitions|Fixed-palette rows by k|After ordinary incidence and pin geometry|
|---|---:|---:|---|---:|
|2,15,22|17|2524|2 → 112|0|
|2,16,21|11|1363|2 → 121, 7 → 4|0|
|2,17,20|7|351|2 → 73, 7 → 2|0|
|2,18,19|5|75|2 → 23|0|
|3,13,23|14|2380|2 → 148, 6 → 3|0|
|3,14,22|5|91|2 → 43|0|
|4,11,24|17|3592|2 → 255|0|
|4,12,23|5|129|2 → 61|0|
|5,10,24|11|2066|2 → 182|0|

Most deeper rows are binary with four-site children. The known pentagonal count of three D edges per four-site child exceeds the local D budget when the rhombus cut is applied, and the number of rhombi at seven cross levels then contradicts the established incidence bound. In the other binary rows there are always at least two four-site children, each carrying a D edge. No three-site child can consist of three D edges because of a disjoint D edge elsewhere, hence *every* child of size three or four contains the same short segment. Four marked short segments on eight occupied digits, or five marked short segments on at least six digits, force eight true cross colours (the five-marks equality case at seven colours must be a full line with no additional support). These cuts exhaust the remaining binary cases. A k=7 row with a >8-site child and two exterior sites fails even the elementary two-circle 2c² bound at c=2. The three k=6 rows at (3,13,23) have a 23-site parent splitting as (10,13) or (11,12); either violates TWO-PINS-ONE-DIGIT-SQUARE-BOUND.md at c=3.

A ≥17-site parent all-distinct at this repeated global scale can use only ordinary hues. The distinct eight-colour transfer fixes its palette to the eight-hexagon spectrum H, and g(8)=19 prevents its size from exceeding 19. This possibility arises only for the 17–19 parents of (2,17,20),(2,18,19), since all other ≥17 parents in the table have at least 21 points. It forces c=8,k=1, so the other large parent has only D-pairs as nontrivial children or a single D triangle. In the pair case four marks on ≥9 occupied children cannot fit c=8. A parent of size ≥17 has ≥9 children; hence it has at most three D edges. The D-triangle alternative also has three edges. In either case at least two D-free anchors exist. The known H-plus-one-larger-distance grade then bounds square twelve by nine in each large root. Even with the pair in the small root this cannot supply 40. If the other large parent happens to be all-distinct ordinary as well, it is itself D-free and gives the same bound.

If all three roots are all-distinct at a single inner scale, the large root must have ≤21 sites by the 22-representative nine-hue cutoff. For the remaining triples, all four residue norms occur, and the possible global bank sizes are (3,2,2,2) (an internally all-distinct ≥17-site root would itself force ten if there were a singleton bank). The triple bank must include D because three ordinary hues would require 120 incidences while the three parents together have at most 3·39=117 edges at any one residue norm. Normalize the diameter to tag 1 in that bank.

In (2,16,21), the complete exact ring table has 36 lifted 21-cliques, including 16 with admissible diameter mass. They have two semilinear full-code orbits. Both have palette rank eight, one assigns the chosen tag a nonmaximal physical square, and the other forces H∪{19}. There are no ambiguous orbits. This has been incorporated in `few-diameters-nine-colour-palettes.mjs`. Since 21>g(8), D is indeed realized in that root. At (2,17,20) the previous twenty-site cap-14 classification also gives H∪{19}. The fixed-palette catalogue allows at most nine square-twelve edges in either large root, again insufficient.

In (2,18,19), the cap is five. If either large root has nine hues then its full ordered palette is H∪{19} or H∪{21}, and the same physical square-twelve bound applies. If both have ≤8 hues their ≥18 all-distinct sites force two positive scalings of H. Distinct scale factors can share at most three values, contrary to nine global hues. The scales therefore agree. This common H must supply the ordinary square twelve, with at most 9+9+1 total occurrences; in particular a D occurring only in the small pair still gives this contradiction.

The remaining 36-extra singletons are covered at all sizes by SINGLETON-THREE-DIGITS-ALL.md; the larger-root 24–28 cases with smaller middle digits need a separate quota grade.