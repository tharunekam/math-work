# Seven tests for extending a B₃ set by two larger integers

Let A be a finite B₃ set of natural numbers, and let x<y both exceed every element of A. Suppose that each can be inserted individually. Write kA for the sum of k elements with repetitions and use integer differences. The simultaneous extension by x and y fails exactly when at least one of the following seven conditions holds.

| Test | Displacement set | A witness on which only this test rejects |
| --- | --- | --- |
| x+y | 3A−A | A=[0,1,12], x=15, y=20 |
| y−x | 2A−2A | A=[0,1], x=4, y=5 |
| 2x−y | 2A−A | A=[0], x=1, y=2 |
| 3x−y | 2A | A=[0], x=1, y=3 |
| 2y−x | 2A−A | A=[0,1,12], x=17, y=20 |
| 2(y−x) | A−A | A=[0,1,6], x=19, y=22 |
| 3x−2y | A | A=[0], x=2, y=3 |

Each listed equality directly gives a collision between two different three-element multisets. For example, 2x−y=a+b−c says that x+x+c=y+a+b. The two new points are outside A, so the unequal multiplicities of a new point distinguish the multisets.

Conversely take a nontrivial collision, cancel copies of x and y appearing on both sides, and orient it so that y has positive coefficient n. After cancellation there must be nonzero coefficients m and n of x and y. If either new site cancels completely, the equal shorter multisets form a collision in one of the individually legal supports (pad both sides by that new site to reach length three). If x and y occur on the same side, that side cannot consist entirely of new sites while the other consists of old points, by strict order. Thus the only surviving same-side three-term equality is x+y+a=b+c+d, the first test. Any less-than-three-term equality can be padded with a common old point when A is nonempty. For A empty the two-point set is always B₃, since a triple is determined by its count of the larger point.

When x and y occur on opposite sides write the y coefficient as n=1 or 2, since three y's exceed every sum not using y. Write the negative x coefficient as −k with k=1,2,3. For n=1 these give the second through fourth tests. For n=2 they give the fifth through seventh tests. Every remaining slot is occupied by an old element after the common padding step. This proves necessity and sufficiency, and the third column witnesses irredundance even with integral nonnegative old sites.

All the signed truth tables depend only on the old row. After preparing 3A−A, 2A−2A, 2A−A, A−A, 2A and A, testing the compatibility of any pair uses seven integer lookups. A proper coloring of the resulting graph bounds how many points can simultaneously extend the row (FrontierPairColoring.necessary).

The independent enumeration in verify_seven_pair_tests.mjs checks every B₃ subset of [0,15] and every individually admissible x<y≤35 above it. It compared 70,197 predictions with direct sorted-triple collision enumeration. Exactly 43,201 pairs failed. Each of the seven tests rejected some otherwise unexcluded pair.
