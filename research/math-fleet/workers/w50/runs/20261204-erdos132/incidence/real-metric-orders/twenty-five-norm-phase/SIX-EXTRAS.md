# Six extra sites on every stable F25 support

Let a finite planar set at a normalized conjugation-stable F25 place with Frobenius conjugation occupy s digits and have n=s+6 sites. At least two true distances occur at most n times. The statement applies to arbitrary multiplicities in the occupied digits.

A single internal hue can occur at most twelve times: sum the planar single-distance maxima on the digits over the partitions of six extras. Putting all seven points in one digit gives twelve; every other partition gives a smaller value. Orders at most eleven are covered by the previously recorded small-order results. Thus under unique rarity all internal edges must be diameters. No four points are equidistant, and an equilateral diameter triangle cannot coexist with a disjoint diameter edge. The remaining profile is six marked digits, each containing one disjoint diameter pair, with one site in each other digit.

Use the leading-direction and cyclic-order census `node matched-leading-census.mjs 6 6 --placements > placements.txt`. Every support of size at most nineteen is excluded before the cyclic stage. At supports 20,21,22 the post-cyclic counts are 222, 42,409 and 24,191. Normalize singleton anchors as described in FIVE-EXTRA-ALL.md. Supports 23 and 24 are in six-seven-high-graded.json; the full plane follows from FULL-PLANE-DIAMETER-FOUR.md and the full-support range.

| Occupied digits | Ring transversals | Nonaffine tangent transversals | Surviving either relative grade |
|---:|---:|---:|---:|
|20|94,550|4|0|
|21|6,794,674|237,940|0|
|22|1,294,198|47,308|0|
|23|126,538|4,224|0|
|24|70,992|2,216|0|

The middle replay fixes the support and assigns one of 25 correction vectors to each occupied digit, with the two anchor vectors fixed to zero. A digit's current domain can be intersected with the permitted neighbors of the possible vectors at another digit. Such propagation cannot delete an actual solution. Branch on a smallest nonsingleton domain until all are singletons. In the tangent case reject an assignment exactly when its two correction coordinates are common scalar multiples of the residue y-coordinate, which is the affine family after anchoring zero and one. Scaling all correction vectors by a nonzero F5 scalar permutes the correction palettes, their abundance tests and the common-norm condition on doubled digits. The program enumerates one palette per scaling orbit and multiplies its counts by the orbit size. Ring palettes are run individually.

For a six-pair matching deeper than the grade, a hue with initial count f and total incident degree S on the six selected representatives can gain f+S+e in total after doubling, where the induced edge count e is at most min(f,floor(S/2),15). This gives the coarse upper bound before testing the actual marked set. For a matching at the same grade, enumerate the alternate correction in every marked digit along with the one common nonzero norm of all six displacements and enforce every cross edge. The original relative-grade argument and the affine obstruction appear in FOUR-EXTRA-ALL.md and NINETEEN-AFFINE-PHASES.md.

For each size from 20 through 22 and both modes run `node matched-middle-graded.mjs 6 SIZE MODE placements.txt --fixed-domains`. For each size 23 and 24 use `node matched-high-graded.mjs SIZE MODE 6`. The combined receipt is six-extra-receipt.json. This is an ordinary finite proof.
