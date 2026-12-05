# Thirteen rooted charts and all eight signed sections

Four further complete rooted Steiner planes extend the nine-rooted-plane packet. The table has 478 distinct physical lines and exactly 21 closed thirteen-point hulls, all complete. They are the thirteen rooted planes and the eight external sections through the endpoint choices of directions 1,2,3. All 383,306 ambient triples have hull size at most thirteen. Each of the 382,828 triples outside the assigned line set can **separately** be completed to a full thirteen-point Steiner plane on the same 133 points while keeping every assigned line. The tested completions for different triples need not agree.

Run `node ../verify.mjs extended` from this directory. The verifier directly checks the line and plane lists, embeds every generated partial triangle into a Steiner system on thirteen points, and selects compatible extra ambient points or ray pairs, using the same criteria as the parent packet. The four added charts are the zero-based rows 11, 16, 25 and 104 of the 109-block root-direction table, with their original physical fillings. Their combination was checked with the nine reselected rooted fillings in the parent packet. The original 109-block physical table itself has fourteen-point obstructions.

| Generated size | Triples |
|---:|---:|
| 3 | 239,510 |
| 4 | 83,475 |
| 5 | 38,456 |
| 6 | 5,488 |
| 7 | 6,412 |
| 8 | 1,490 |
| 9 | 1,481 |
| 10 | 396 |
| 11 | 647 |
| 12 | 491 |
| 13 | 5,460 |
| 14 or larger | 0 |

A simultaneous extension of these exact fillings is excluded by the two explicit triangle hulls in ../two-triangle-obstruction.md. The two seeds share a forced plane containing at least sixteen distinct points.
