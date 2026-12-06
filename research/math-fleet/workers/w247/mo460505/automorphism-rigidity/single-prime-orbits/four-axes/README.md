# Four complete seven-point orbit sectors on 133 points

This is a complete physical Steiner triple system of order 133 with full automorphism group C7. Its 418 translation starters develop without repeated pairs to 2,926 physical lines. On each of four disjoint seven-point orbits, **every triple spans a 13-plane**. This verifies 140 distinct marked triples in one system.

The coordinates are 7j+i, with fiber j and phase i and the common translation adding one to every phase. The four marked fibers are 0, 14, 15 and 16. Each contributes two orbits of seven 13-planes using the single-axis construction in the parent directory. Four copies were placed by permuting the nineteen fibers, choosing a phase in each, and applying a common unit multiplier to its seven phases. Their 56 prescribed planes were then completed to an exact 133-point Steiner multiplication table. The fully specified starters are independent of the search used to find them.

Independent enumeration of all 383,306 unordered triples is recorded by exact counts below. Each of the 140 marked triples attains thirteen points after exactly three rounds of closing under pair products.

| Closure size | Number of unordered triples |
|---|---:|
| 3 | 2,926 |
| 13 | 14,560 |
| 133 | 365,820 |

The 56 known 13-planes are the only proper closed subsystems larger than a line. In particular a triple outside the listed size-3 and size-13 cases generates the entire system. A proper closed set containing a noncollinear triple would itself have every noncollinear triple generating a 13-plane; the subsystem divisibility argument from the parent proof forces its size to be thirteen. The complete table therefore gives a literal positive example on all 133 points for the four marked orbits, while the count of whole-system closures distinguishes it from a (133,3,13) geometry.

For the full automorphism calculation, initially color each point by the number of 13-planes containing it. Refine with the unordered pairs of colors on the 66 physical lines through each point. The first refinement of four initial colors separates all nineteen point orbits. In particular the first fiber is intrinsic, and it generates the complete table. Propagating every one of its 5,040 permutations through products leaves precisely its seven phase translations.

Run `node verify.cjs` and compare the entire output with `receipt.json`. The accompanying Lean source independently encodes the nineteen phase-zero multiplication rows, the 56 explicit planes and the 140 marked triples. Its hosted kernel check is tracked separately from the already completed finite verification.
