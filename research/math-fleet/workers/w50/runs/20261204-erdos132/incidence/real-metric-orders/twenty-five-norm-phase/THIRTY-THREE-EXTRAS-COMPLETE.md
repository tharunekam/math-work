# All 33-extra profiles in the stable F25 field

At a conjugation-stable F25 Frobenius place, every normalized finite planar configuration with s occupied first residue digits and n=s+33 sites has two different positive distances with at most n unordered realizations each. This extends the ordinary-and-finite proof in THIRTY-TWO-EXTRAS-COMPLETE.md to every 0≤n−s≤33. The field hypotheses matter; the unrestricted Erdős problem and a complete Lean assembly remain open.

## Finite profile accounting

Run `node stable-thirty-three-summary.mjs` for the finite frontier. The underlying commands use the separate unrestricted g(8)=19 upper-bound theorem at the immutable eight-distance paper (EIGHT-DISTANCE-SCOPE-CORRECTION.md). Classification of large eight-distance models is invoked only for the stable normalized chart whose first digits are all distinct. The frozen finite input has 815 filtered multiplicity profiles.

All supports of size two or four are already covered for arbitrary weights by BICHROMATIC-DIAMETER-SUPPORTS.md. At support three or five its only outstanding residue supports are respectively the equilateral triangle and the full line. The additional pin/spectral search checks 1,204 weighted placements from 56 three-support profiles and 407,275 from 142 five-support profiles. Before the small fixed-palette grade it retains 114 and 3,260, respectively. The final sixteen low-support shapes and their ordinary closures are:

* (3,6,27),(4,5,27): the seven-hue, nine-pin inequality of THREE-DIGIT-VARIANCE-CUT.md;
* (3,8,25),(4,7,25),(5,6,25),(4,8,24),(5,7,24),(6,6,24): SATURATED-PENTAGON-CROSS-PALETTE.md including the fixed ratio-three residual;
* (12,12,12): BALANCED-TWELVE-DIGIT-OVERLAP.md;
* (3,14,19),(3,15,18): THIRTY-THREE-SMALL-DIAMETER-COVERS.md;
* (2,15,19),(2,16,18),(2,17,17),(1,16,19),(1,17,18): THIRTY-THREE-JOINT-MATCHINGS.md.

At support ≥6, `outside-pin-bank-caps.mjs` and `outside-pin-product.mjs` leave these nonempty heavy tables. Every last column is zero.

|Support|Heavy profiles after bank cap|Exact weighted placements|Survivors|
|---:|---:|---:|---:|
|6|52|1,364,844|0|
|7|57|8,892,954|0|
|9|1|127,872|0|

The four intermediate profiles consist of (16,19) or (17,18) together with four or five root singletons. They are among the nine cases in THIRTY-THREE-JOINT-MATCHINGS.md. All other outstanding profiles have digit sizes at most four.

## Marked triangular and rhombic digits

Run the `dense-calibrated-shape-grade.mjs` tests emitted by the summary command. The capacity for all cross colours is the integer quotient of the root cross edge count by n+1. As in the 32-extra grade, every four-site digit in these nineteen families is a short-edge rhombus. All but at most the stated deficit of three-site digits are equilateral triangles of the same short side. The grade tests every possible exempt triple. RHOMBUS-FRAME-CROSS-COST.md supplies the early total-colour cut, and FIVE-HUE-BANK-THIN-COLOUR.md supplies the physical frequency cut in the remaining dense five-colour banks.

|Support|Numbers of digits of weights 2,3,4|Exempt triple budget|Maximum cross colours|Weighted placements|Survivors|
|---:|---|---:|---:|---:|---:|
|15|0,12,3|2|21|1,281,735|0|
|16|4,7,5|0|22|2,559,997,440|0|
|16|3,9,4|0|22|711,110,400|0|
|16|2,11,3|0|22|77,575,680|0|
|16|2,8,5|1|22|3,839,996,160|0|
|16|1,13,2|0|22|2,983,680|0|
|16|1,10,4|1|22|426,666,240|0|
|16|0,15,1|0|22|28,416|0|
|16|0,12,3|1|22|12,929,280|0|
|16|0,9,5|2|22|426,666,240|0|
|17|2,8,5|0|22|17,569,712,160|0|
|17|1,10,4|0|22|1,952,190,240|0|
|17|0,12,3|0|22|59,157,280|0|
|17|0,9,5|1|22|1,301,460,160|0|
|18|2,5,7|0|23|95,493,958,560|0|
|18|1,7,6|0|23|31,831,319,520|0|
|18|0,9,5|0|23|2,652,609,960|0|
|18|0,6,7|1|23|6,366,263,904|0|
|19|0,6,7|0|23|7,868,388,528|0|

In total there are 173,154,295,583 weighted placements. A zero certified for every continuation of a fixed prefix is charged its exact multinomial number of extensions; it is unnecessary to visit each terminal placement individually. All nineteen results, including the final support-19 orbit census, have been replayed with the structural cut. New core numerical checks were performed by running the same JavaScript source in V8. These are finite ordinary proofs and computer certificates, separate from native Lean module receipts.