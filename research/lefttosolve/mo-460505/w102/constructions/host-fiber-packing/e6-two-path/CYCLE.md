# Exclude the 5-cycle, edge, singleton graph

Under exactly the conditional assumptions of PROOF.md in this directory and Q428-FIVE-SPACE-AND-SIX-EDGE.md at bc1dc6fc7ef63054ff07de7f6cb5e67b2be57c3d, the graph with 5-cycle, edge and singleton is impossible. Hence the entire (8,4,20,5) histogram now requires two four-vertex paths, projecting to distinct directions of V/U.

The five-cycle has disjoint consecutive pair labels, including at the closing vertex, and all five labels are different. Normalize the first three vertices as in PROOF.md. Independently enumerate all closing increments and nonedge distances. There are eight normalized cycles before the edge or singleton is placed. Choose an unused pair label for the edge and all four signed increments; the remaining four labels must be allocated to the two edge endpoints and singleton (two disjoint labels). There are 160 normalized cycle/edge-increment rows and each permits an endpoint-label allocation.

Each of the three components lies in a single quotient direction. Enumerate the five equality patterns of the three directions: all same, exactly cycle=edge, exactly cycle=singleton, exactly edge=singleton, all distinct. With two distinct directions a quotient basis change and shear make the first component in each direction start at zero. Other components with an already used direction have arbitrary offsets in F3^5. With three distinct directions normalize cycle and edge to the two quotient basis vectors and the singleton to their sum: projective rescaling of the two basis vectors permits this without changing the normalized signed cycle steps, because signs on the A coordinates can restore the cycle normalization. The singleton still has all 243 offsets. Cap and nonedge tests are the same as PROOF.md. For the three-distinct case the only cross-component cap obstruction is equality of the singleton affine offset to the sum of a cycle and edge offset. This is equivalent to the projective collinearity test. The independent integer code uses general projective pair sums; the tuple code uses this quotient reduction.

| quotient pattern | normalized rows | rank 4 | rank 5 | rank 6 | rank 7 |
|---|---:|---:|---:|---:|---:|
| all same | 282240 | 7120 | 92400 | 182720 | 0 |
| cycle=edge only | 6480 | 0 | 0 | 1440 | 5040 |
| cycle=singleton only | 13920 | 0 | 0 | 4160 | 9760 |
| edge=singleton only | 25920 | 0 | 0 | 7040 | 18880 |
| all distinct | 37280 | 0 | 0 | 13360 | 23920 |

No rank 3 rows. All rank 4 rows are in the all-same case, and their 14,240 allocations fail the ten-host checks of PROOF.md: 1,824 by intersection size, 12,016 by intersection short status, 400 by foreign compulsory secant. Zero survivors or deferred cases. The two implementations agree byte-for-byte on the full 23-line stdout (including all rank counts). No Y search is needed in this graph shape.

Python 3.13.5 command python cycle.py, source a read-back exact blob 7e3627e3f38a5a41fbe4ef7c69c99d207fae1922 at e6190f5bdeb923e53515ce4c22ec540937d09eb8, depends on verify.py at a02f63b6e307dec650eff5bc465f7126de842ff5. Source SHA256 35085d2f3c139135ef037d4bf9d31924d21378777b4412d1620304327996cd04.
Independent GCC14.2.0 command g++ -O3 -std=gnu++20 cycle.cpp -o cycle && ./cycle, source SHA256 b20bae63cd70b9e4b8d1e0054c07bc22bdde3e8759b39d815b4b2a31949b193e.
Both exit zero and stdout SHA256 b52624315138821699dafdecf5b13cd8ce752d479c5b690add3d42153b26f4c0.

No claim of Lean checking or unrestricted solution. This checkpoint changes no hosted signed-case reservation or central registry record.
