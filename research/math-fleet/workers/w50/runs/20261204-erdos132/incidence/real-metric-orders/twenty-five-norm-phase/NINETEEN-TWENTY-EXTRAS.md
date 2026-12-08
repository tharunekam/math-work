# Nineteen and twenty extra sites on every stable F25 support

Let s be the number of occupied digits of a planar configuration at a normalized conjugation-stable F25 place with Frobenius conjugation. If n=s+19 or n=s+20, at least two true distances have multiplicity at most n, with arbitrary digit multiplicities.

## Paired short triangles

Two equilateral triangles of the same short side length in distinct digits have at least four true cross lengths. A short triangle paired with a diameter rhombus of the same short side has at least five. Use the squared metric 3x²+y² and the same integer distance rows and leading coefficient reduction as ORIENTED-RHOMBI-THROUGH-SIXTY-NINE.md. Represent a triangle by (1,0),(0,1),(0,−1) and the rhombus by these points together with (−1,0). Enumerate all 36 leading equality codes for each pair without quotienting by changes of local frames. With three triangle-triangle hues, exactly 18 refined partitions occur, all forcing both rotation coordinates a and b to vanish. This contradicts a²+3b²=1. With four triangle-rhombus hues, all 486 refined partitions yield an inconsistent affine system. These are exact integer row reductions.

The support graph bound also follows by exhaustive traversal of all F25 subsets containing zero, using translation invariance. A one-bank independent subset has size at most seven. Two excluded banks allow at most four or five digits according as their ratio is 2 up to inversion, or 4. Three excluded banks allow at most three digits. Thus a set of at least 2, 4, 6, or 8 digits realizes at least 1, 2, 3, or 4 distinct nonzero norms, respectively. Denote this lower bound by b(m), setting it to zero for m≤1. Run `node paired-triangle-cross-spectra.mjs` for both exact tables.

## Joint inner and cross quotas

The pure diameter matching is handled by matched-joint-orders.json. For other configurations begin with the general inner diameter cover. Apply the classified shared inner spectra from SMALL-STABLE-DIGIT-SPECTRA.md. Suppose a residual profile has maximum digit size four and total inner pairs E<2(n+1). A four-site digit forces at least two distinct internal lengths, and the total supply and unique-rarity assumption force exactly two: a short length and the global diameter. The maximum number of short edges is 1, 3, 5 at respective digit sizes two, three and four. Let δ be the sum of these maxima minus n+1. If there are z four-site digits, at least z−δ of them realize five short edges and are diameter rhombi. If at least one rhombus is forced, the two squared lengths have ratio three. The full four-point catalogue for that ratio contains just the frequency rows (5,1) and (3,3), and the latter has an odd diameter triangle. A diameter triangle cannot coexist with a disjoint diameter edge in another four-site digit. Consequently every four-site digit is a rhombus whenever one is forced. Every three-site digit except at most δ is a short equilateral triangle.

Let R count the forced rhombi and T count triangular digits, including the R rhombi. At least b(T) norm banks must have four or more true hues and at least b(R) must have six or more. Their contribution is at least 4b(T)+2b(R). If s≥8 the other 4−b(T) banks give at least one more each as a lower bound; any surplus triangle bank only strengthens this bound. The independent large-rhombus estimates from the corrected eight-chart proof also apply. Compare the total cross supply with n+1 times the resulting lower bound on abundant true cross lengths.

## Complete replay

For each t=19 and 20, run the following commands, replacing T by t.

```sh
node inner-diameter-cover.mjs --profiles T T > profiles.txt
node filter-triangle-support-profiles.mjs profiles.txt > filtered.txt
node low-support-cross-spectra.mjs filtered.txt 500 > placements.json
node classified-inner-spectra.mjs placements.json
```

| Extra sites | Normalized placements checked after the inner filters | Residual placements | Different residual multiplicity patterns | Patterns funding all required hues |
|---:|---:|---:|---:|---:|
|19|165,415|345|17|0|
|20|635,104|514|21|0|

The largest per-support residual count is 475, so retaining 500 samples covers the complete survivors. All positive residual placement counts occur at supports two through five. The final checks use the common stable three-, four- and five-length catalogues and the remaining diameter-edge budget. The per-support counts, all residual multiplicity patterns, and their individual exclusion methods are in nineteen-twenty-extra-receipt.json. These are ordinary finite proofs.
