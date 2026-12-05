# Counting complete central pencils for the 65-direction template

The eight prescribed signed planes on 65 rays admit the following numbers of complete projected pencils. Each count retains the incidence of the third forced primary root plane and labels every direction. In the final column the other two complete central pencils are held at the particular witness supplied in the parent directory.

| Central direction | Projected complete pencils | Physical tables including the third forced primary plane | Projected pencils with the other two fixed |
|---|---:|---:|---:|
| 1 | 17,610,832 | 17,230,592,664,441,250,409,925,836,800,000,000,000,000 | 1,578 |
| 2 | 17,301,824 | 30,576,918,070,548,534,834,023,628,800,000,000,000,000 | 252 |
| 3 | 17,303,008 | 25,016,050,224,122,403,524,234,444,800,000,000,000,000 | 2,273 |

Thus at least 4,101 distinct labeled triples of complete projected pencils realize the same eight external sections. Each of the three families in the last column permits changing one of the given pencils while retaining the other two. Two such families intersect only in the original three-pencil witness. Their tables have compatible physical fillings because different root blocks share at most one entire root ray and the specified external-plane traces are respected.

## Enumeration

Fix one of directions 1, 2, 3. A projected external line through it forces its other two directions into one of its six-direction blocks. Taking connected components of these pair constraints gives two fixed components of size five, ten components of size three, and twelve components of size two. The unused direction is 66. The two size-five components already fill two of the thirteen blocks. Exactly two of the remaining twenty-two components must go in each remaining block. Each of the ten size-three components pairs with a distinct size-two component. The last two size-two components share the eleventh block with direction 66.

The candidate block must meet every external section in one projected point or the three projected points of a known section line. It must meet the fixed primary block away from the central direction in at most one direction. These tests capture the additional necessary compatibility with the given planes. Conversely the exact local pair-cover calculation constructs an STS(13) for every candidate retained by these tests. Distinct chosen blocks in one pencil intersect only in the central direction, so their local physical fillings are independent.

For each candidate block, the transverse triples complete precisely the as-yet uncovered cross-ray pairs. The checker enumerates these exact covers after including all compulsory rows. An unweighted matching recurrence on the ten size-three components gives the projected count in column two. Multiplying the weights along each matching and summing gives the physical count. Each of the three primary root planes has forty local fillings. The receipt distinguishes the count on the central pencil alone from the count with the additional primary plane filled. The simultaneous counts with the other two fixed apply the same recurrence after also testing intersections against all 23 remaining prescribed blocks.

Run `node verify.cjs` in this directory. The computation reads the parent `witness.json`. The counts have been reproduced by two independent exact-cover implementations, one returning full option tables and a second returning just their cardinalities. The numbers concern labeled partial incidence structures. A full direction design still requires 143 blocks, and a full ambient solution must also satisfy the 13-point closure condition.
