# Conservative restoration of 28 and 29 extra sites

Continuing the g7-only replay, t=28 and t=29 hold for every occupied support and every digit multiplicity at the stable F25 place. Together with the preceding receipts the continuous established range is now 0≤t≤29. This restores these two counts from the eight-distance scope correction without assuming g(8)=19 for arbitrarily repeated digits.

Run `conservative-g7-profile-replay.mjs 28 29`. The complete conservative low-support counts (weighted placements, residual placements before the fixed spectrum grade) are 792,51 at s=3 and 191 400,1 100 at s=5 for t=28, and 888,66 at s=3 and 254 650,1 350 at s=5 for t=29. All new high-support inputs have a unique heavy digit; outside-pin-bank-caps followed by outside-pin-product gives no survivors. At t=28 the final added counts are 15 profiles / 309 270 placements for s=6 and 19 / 2 255 064 for s=7. At t=29 they are 25 / 583 050 for s=6, 26 / 3 891 804 for s=7, 2 / 17 009 190 for s=11 and 3 / 7 055 136 for s=12. Historical common high profiles use the independent weighted cross grades cited in the original packet. Two- and four-digit configurations use the all-size two-colour bank theorem.

Every remaining low-support shape has two small outside digits and one large digit B. The large digit has 21 or 22 sites and the **global inner budget is eight** in each case. Thus B uses all eight, by the proved g(7)=16 bound, and in particular it contains D. The outer cross quota allows at most seven hues. A nonparallel, nonperpendicular anchor-pair direction in an outside digit would allow at most floor(7²/4)=12 sites in B, by the triangle-free leading-increment graph and uniqueness of the circle intersection in that residue digit. Every outside-pair direction is therefore parallel or perpendicular to its line to B. The outside digits contain no equilateral triangle. Use the certified triangle-free fixed-length maxima 2,4,5,7,9 at orders 3 through 7 to subtract their largest possible contribution to each ordinary colour.

The B chart with only distinct digits is ruled out directly by EIGHT-DISTANCE-CLASSIFICATION.md since it has more than nineteen sites. A repeated B chart with support at least sixteen needs nine cross hues by REPEATED-DIGIT-NINTH.md. These applications use the **distinct-residue** theorem only on a transversal. For the smaller supports use the updated `nine-hue-inner-quotas.mjs m Q Dcap U 8` and pass its JSON to `nested-cross-palette-quotas.mjs file 7`. The final numeric inputs are below. Here Q and U are lower and upper ordinary multiplicity bounds in B. Dcap is its permissible global inner diameter budget; retaining an unnecessarily large upper bound only weakens the finite test.

| t | Outer weights | Q | Dcap | U | Nonmatching nested profiles left by scalar/spectrum/mark tests |
|---:|---|---:|---:|---:|---:|
|28|3,7,21|21|10|41|2|
|28|4,6,21|21|7|38|1|
|28|5,5,21|22|6|37|0|
|29|3,7,22|22|24|56|3|
|29|4,6,22|22|21|53|3|
|29|4,7,21|20|6|38|2|
|29|5,5,22|23|20|52|0|
|29|5,6,21|21|4|36|0|

When k=1 inside the nested split, D is its only such colour. A diameter triangle cannot coexist with another disjoint diameter edge, and otherwise ≥6 doubled digits are needed since the B support has size ≤15. Six digits with a common segment already require eight cross hues, exceeding the remaining seven. For the displayed nonmatching cases all rows have support at most seven. They have only the shapes (1,10,10), (3,3,3,4,4,4), (1,1,10,10), (2,10,10), (3,3,4,4,4,4), and (7,7,7), with the explicit k,c assignment in the quota generator. Every one fails the nested projected pin and congruent-segment grade. The calculation of `nine-hue-inner-quotas.mjs` itself uses g(7)=16 and g(8)≤33 from the diameter-cover recurrence. No step requires an unnamed higher-order physical catalogue.
