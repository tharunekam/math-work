# Eight independent destinations force at most 271 ordinary triples on fifteen vertices

Suppose a tetrahedron-free ordinary family H on fifteen vertices has 272 triples. Let O be eight vertices independent in the link of a marked vertex c. A deletion inside O retains an independent seven-set, so it has at most 218 triples because every E219 and E220 link has independence at most six. Each of the six other noncentral deletions retains eight independent vertices, so it has at most 217 by the unconditional order-fourteen marked exclusion. Since the sum of all fifteen deletion sizes is 12·272, the centre deletion K has at least 12·272−8·218−6·217=218 triples, and at most 220 by the ordinary extremal bound. Every vertex in O has degree at least 54 in H and loses at most six incident triples on removing c, so has degree at least 48 in K.

If K has q=219 or 220 edges, only 28 and three marked choices, respectively, have eight vertices of degree at least 48. Restoring c must add 272−q pairs among the 63 pairs outside the 28 internal pairs of O. There are at most q−209 omissions. Each marked choice contains q−208 pair-disjoint ordinary triangles whose pairs are all available to this link. Tetrahedron-freeness requires a separate omission for every triangle, excluding the extension.

If K has 218 ordinary edges, equality in the deletion sum forces every deletion inside O to have 218 edges and each of the other six noncentral deletions to have 217. The eight O vertices have total degree at least 384 in K. Its remaining six vertices have degree sum at most 3·218−384=270. Choosing r outside O with degree at most 45 therefore leaves G=K−r of size q=173 or 174. Now H−r has 217 edges. Upon restoring c to G, exactly 217−q new edges must fit in fifty available pairs, leaving q−167 possible omissions. Every marked thirteen-point choice has at least q−166 pair-disjoint eligible ordinary triangles, which excludes it.

For each pair uv outside O, the possible colours are the a in O for which auv is an ordinary triple. A partial proper edge-colouring of the outside pairs selects pair-disjoint ordinary triples. Distinct selected pairs cannot repeat the outside pair; incident pairs cannot repeat their marked colour, so no marked–outside pair repeats either. The search enumerates every available colour of its chosen pair and also permits skipping that pair. In all 17,473,599 flags on the 13,577 E173 families it finds a packing of at least seven pairs. In all 177,606 flags on the 138 E174 families it finds at least eight. It also finds the required eleven or twelve on the 28 and three higher fourteen-point flags. The separate native 31-flag growth test rejected all thirty-one by greedy triangle packing at its root nodes.

The proof rules out an independent eight-set in every E272 ordinary family on fifteen vertices. Deleting ordinary edges from any larger family preserves a marked independent set, so the statement also holds for all larger ordinary families.

## Replay

```sh
node verify.cjs ordinary13.txt.gz ordinary219.txt.gz ordinary220.txt > replay.json
cmp replay.json receipt.json
```

The W67 input blobs are 037333a6630b89dc43b2823c3df5791317412ed9, ee1de13a905c2f17aaaa87d410d86acc6e5967d8 and 57cf51797ba3bd9ac1fa52c32d5a7ede36f44766, respectively. The receipt records the SHA-256 digest of each uncompressed input. MarkedTrianglePacking.lean is a helper candidate converting a certified packing into the link bound. Kernel verification of that helper is separate from the completed finite native replay. The independent-set bounds at orders thirteen and fourteen have a separate marked-link predecessor packet.
