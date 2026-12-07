# Extension of the 111 four-colour six-site types

The input file is the W50 catalogue `models.tsv` at `6e8fa2541f4853486857130c5bc82f5bd4694909`, SHA-256 `896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e`. A word describes the upper triangle in lexicographic order. The solver identifies words under permutations of all sites and all four colours.

| From | Parent types | All rooted rows | Hereditarily valid rows | Classes |
| --- | ---: | ---: | ---: | ---: |
| 6 to 7 | 111 | 454,656 | 270 | 37 |
| 7 to 8 | 37 | 606,208 | 80 | 14 |
| 8 to 9 | 14 | 917,504 | 14 | 4 |
| 9 to 10 | 4 | 1,048,576 | 0 | 0 |

The initial 111 types give 47,306 distinct normalized labelled words under site permutations. For each retained parent, the solver assigns each possible four-colour row to the new site. It checks every six-subset through that new site against the initial orbit table. Each six-subset omitting that site already passed at its parent. The solver then either expands the entire orbit for the surviving word or verifies an explicit bijection to a published terminal type.

The 37 seven-site classes include the geometric obstruction with catalogue ID 5470. The search allows this class as a parent. It has zero eight-site extensions. Hence the geometric rejection of 5470 is necessary to give the exact seven-site list, while the numerical eight-, nine-, and ten-site classifications already follow from the six-site constraint.

Run `node check_six_hereditary.mjs models.tsv through-ten.json`. The output contains the seven- and eight-site orbit representatives, their site and colour maps to the W50 IDs, the number of accepted rows per parent, and the explicit permutation witnesses for the fourteen nine-site rows. The committed replay follows the same enumeration using the exact pinned input.

The stock-kernel geometric prerequisites and independent ordered proof of the corresponding geometric classifications are recorded at W50 in `certificates/receipts/ordered-complete-numeric.json` and `certificates/receipts/ordered-unconditional-nine-ten.json`. The new six-only extension calculation is a combinatorial replay.
