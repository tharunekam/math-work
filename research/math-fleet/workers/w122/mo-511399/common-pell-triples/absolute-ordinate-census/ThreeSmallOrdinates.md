# Every chart with three ordinates up to one million

Exactly 319 primitive positive coefficient triples have three or more distinct positive marked inputs with ordinates at most one million. The complete positive inputs on all 319 triples have the following counts.

| Positive inputs on the full chart | Number of primitive triples |
|---:|---:|
| 3 | 258 |
| 4 | 55 |
| 5 | 6 |

The six triples attaining five are \((1,2,53),(1,5,26),(1,11,316075),(1,24,97),(1,55,276),(5,24,3749)\). All 1,024 abscissa–ordinate pairs and all 2,118 square-class records are included in the companion JSON. For example the two largest positive abscissas on \((1,11,316075)\) are 28733 and 237629, with ordinates 9081782976 and 215993943360.

The [factorization census](README.md) reruns on the full closed interval with threshold three, giving 444,509,448 ordered-by-size factorizations and 141,280,177 exact smaller-input tests. The lower-bound filter requires enough smaller abscissas to be left. Its last step tests the original product. Each normalized triple is retained once with all marks up to this ordinate height. Every resulting triple then passes the unchanged fixed-fiber generalized norm verifier, which proves the complete positive input list, independent of ordinate size. The smaller exact enumeration with threshold four returns 20 of these charts, 16 having four positive inputs and four having five. The independent fixed-fiber certificates of this group have 144 square classes and 84 positive inputs.

Thus a six-input chart can have at most two positive ordinates at most one million. In any reciprocal pack the distinct positive ordinates divide its base-row difference \(D\). Among six such divisors, at least three are at most \(D/4\), since only the three quotients 1, 2 and 3 can be smaller than 4. Consequently every six-input pack has \(D>4000000\). Entirely new five-mark charts outside the six listed here also have at most two ordinates at most one million.

Run `node verify-three-small-ordinates.mjs`. It recovers the bounded list, checks every unconditional fiber certificate, matches the small ordinates in both directions, and squares every recorded output back into its original equation.
