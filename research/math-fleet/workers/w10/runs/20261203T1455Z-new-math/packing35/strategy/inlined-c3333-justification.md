# Exact meaning of the inlined C3333X3 model

The prepared input is SHA-256 `83be4fa72fd7888a6969e7b51327f42ec8f9a302f2052955ad7c01e83268871a`, with 18,642 variables and 352,737 clauses. Its complete builder is `inlined_c3333.py`, SHA-256 `8b800c6af56daf74dc4b519190e5a2a87c405dfbda0b20934985acf07a2406f3`. This note describes the intended mathematical equivalence and the separate certificate obligations; it does not assert that the input is UNSAT.

## Variables and physical completeness

The original interface variables 1 through 11,258 retain their meanings. These include 756 physical placements meeting the central cross, corner-pattern flags, actual cross-hole bits, and interface counter/covered-cell auxiliaries. Every private variable of every quadrant oracle is renamed, including its internal tile variables, private hole variables, and selector auxiliaries.

| Quadrant | Private interval | Internal placements | Private holes | Selector auxiliaries |
|---|---|---:|---:|---:|
| NW | 11259–13104 | 900 | 289 | 657 |
| NE | 13105–14950 | 900 | 289 | 657 |
| SW | 14951–16796 | 900 | 289 | 657 |
| SE | 16797–18642 | 900 | 289 | 657 |

The intervals are disjoint and avoid all original master variables. The checker validates every one of the 470,744 copied signed literal occurrences against an independently enumerated mapping and its inverse. The 756 shared physical placements and four sets of 900 private placements partition all 4,356 legal V placements, without omission or duplication.

The base interface checks non-overlap of complete interface footprints everywhere they reach. Each quadrant's exact-cover constraints check its internal placements against one another and against every interface placement meeting it. Internal placements of different quadrants cannot overlap because their footprints lie in disjoint quadrants. The central cross and four quadrants partition the board. Consequently a satisfying assignment gives exactly one tile or designated hole at every board cell, with all five-cell footprints physically disjoint.

## Hole budgets and the two directions

Each quadrant selects exactly one three-hole pattern. The private hole variables are equivalent to membership in that selected pattern: each selected flag implies its three holes, and each private hole implies a supporting selected flag. The cross has exactly three holes. A satisfying assignment therefore has 15 uncovered cells and 1,210 covered cells. The disjoint tiles each have five cells, so there are exactly 242 tiles. The SAT-output verifier recounts these cells and tiles directly rather than relying on the arithmetic auxiliaries or the solver's status label.

Conversely, consider a physical 242-tile packing in the C3333X3 branch. The separately replayed source catalog completeness result supplies its three-hole pattern in each quadrant. Assign its interface placements, internal placements, and hole variables their physical values. Assign the covered-cell variables from the actual interface union. The counter and adder variables can be assigned their encoded sums, and the selector auxiliaries their encoded prefixes. Area modulo five and all four signed stripe balances hold because the residual tiles are complete V pentominoes. This satisfies the original interface and all four renamed exact quadrant CNFs.

The additional 56,472 preserved clauses have their own necessary-condition derivations: full closed-boundary component arguments, exact quadrant assumption-core checks, explicit resolution steps, and square symmetries. The eight added units come from two independently checked NW impossibility tests, transported by the square's symmetries. Their exact local CNF is regenerated, and all of its added physical-collision clauses are verified present in the global interface base. No sampled absence of a tile is treated as a theorem.

Thus excluding the strengthened input is useful only together with those derivations. A future Lean proof cannot treat the local SAT engines' UNSAT reports as axioms. It must certify the required clauses or obtain a new proof from a smaller, formally justified base that omits them.

## Transposition normalization

The 658 NW three-hole patterns are paired by transposition into 329 pairs with no fixed pattern. The input adds the disjunction of one representative flag from each pair. Every C3333X3 packing either already has a representative NW pattern or has one after transposing the **entire board**. Transposition preserves physical packing, the four equal quadrant budgets, the cross budget, and the full source catalog.

This is a statement about the existence of an oriented witness. It does not assume any packing is itself symmetric. It also does not require that the auxiliary-variable CNF has a syntactic transposition automorphism: after transposing the physical packing, the counters and other private auxiliaries can be assigned afresh.

## Controls and outcome discipline

Four separately reflected source local packings, one in each quadrant, satisfy the renamed quadrant CNFs plus the added unit clauses in an independent MiniSat22 check. The inverse assignments satisfy the original unrenamed CNFs, and the returned tilings are checked as exact quadrant covers. These are meaningful local controls; no known complete C3333X3 positive control is claimed.

A returned SAT assignment is accepted only after direct full-board verification of 242 legal pairwise disjoint placements and exactly 15 holes, as well as every input clause. An UNSAT response is recorded as `UNSAT_REPORTED` until its proof and all required strengthening premises are certified. A time-limited UNKNOWN response establishes neither outcome.
