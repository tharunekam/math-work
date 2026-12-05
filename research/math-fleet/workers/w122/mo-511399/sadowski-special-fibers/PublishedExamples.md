# Complete inputs for four further published examples

The four coefficient triples below have exactly five positive square-producing inputs each. The original examples were previously listed on MathOverflow. The rank-six example was found by Christopher Sadowski. https://mathoverflow.net/questions/511399/how-often-can-an1bn1cn1-be-a-square

| Coefficients | Rank | All positive inputs | Certified upper exponent |
| --- | ---: | --- | ---: |
| 1, 10, 1407 | 5 | 1, 36, 624, 1057, 96236 | 876 |
| 1, 11, 316075 | 5 | 3, 15, 29, 28733, 237629 | 876 |
| 1, 8, 28440881 | 4 | 1, 666, 609960, 3555109, 20720703 | 606 |
| 3, 19, 7858099 | 6 | 8, 101, 161, 97921, 137861 | 1198 |

Use the uniform estimates and elliptic logarithm argument of [AllHeightCensus.md](AllHeightCensus.md). These four curves pass all its coefficient, conductor, discriminant, height, and torsion checks. To obtain the full-rank generators, PARI/GP 2.17 returned equal lower and upper ranks from ellrank on the monic model, given the five positive points and the point over x=0. All returned rational coordinates were checked in the exact curve equation. The binary certificate for each curve bounds every positive input below ten to the displayed exponent. The more extensive generalized-Pell enumeration through 10^1400 and the independent finite search through the proven bound agree exactly. FLINT/Arb reproduced the real intervals and verified the integer Gram determinants for both lattice stages on all four curves.

The JSON lists all roots as exact decimal strings. The base64-encoded gzip bundle contains the full rank outputs, the unimodular lattice bases and the Pell ledgers; its decoded, decompressed SHA-256 is 26de3bb1f58ce6c4700e6149d24b820e61d5f730b67110f11da0ce632a7475e5. Run published_models.py with the three coefficients to replay the PARI and Pell computations. The common drivers census_height.py, census_archimedean.mjs and check_archimedean_9932.py supply the independent numerical tests.

Together with the seven five-input examples in [the 381-curve census](AllHeightCensus.md) and [the t=9932 fiber](AllHeight9932.md), this accounts for all twelve explicitly listed distinct numerical examples with five square-producing inputs on the linked MathOverflow question. The other fibers of the infinite families are separate cases.
