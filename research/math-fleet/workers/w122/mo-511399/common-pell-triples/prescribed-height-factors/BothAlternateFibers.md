# Both alternate coefficient triples have exactly three positive inputs

The second exceptional replacement from [the 330-class calculation](AllThreeOfFiveReplacements.md) is now resolved at all input heights. On \((1,28440881,50555242668840)\), the four admissible square-class rows of the original product give exactly three positive inputs.

| Input | Positive square root |
|---:|---:|
| 1 | 53,625,286,782 |
| 609,960 | 18,063,712,477,683,367,561 |
| 20,720,703 | 3,576,525,793,640,760,103,264 |

The first alternate triple, \((1,97,17480760)\), also has exactly its three recorded inputs, by its separate four-class calculation. Each ordinate is checked directly in the original equation by the standard `genericCover` entrypoint.

The unrestricted coefficient searches yield a stronger simultaneous statement. For each of the 110 choices of an original coefficient triple and three of its five marked heights, pool **every positive integer coefficient** whose square-class vector at those heights equals the vector of any of the three original coefficients. Form all unordered triples of distinct coefficients drawn from that pool, allowing all three choices to change at once. There are only 116 chart and height-set indexed triples to test. Exact evaluation of the three original products leaves only the source triple and the two displayed alternatives across all choices. Thus no six-input example arises from any of these entire coefficient pools. This assertion uses the named square-class vectors; unrestricted coefficients with different vectors remain possible.

Run `node verify-pooled-classes.mjs` to replay the finite aggregation and both all-height certificates. Dujella's published five-input example is the source of the second alternate triple.
