# NW17 complete boundary-profile experiment

**Result: 2,000 distinct verified profiles; UNKNOWN at the prescribed profile
limit.** Total wall time was 72.77 seconds, including geometry checks, static
CNF checks, compression, and output. Solver CPU time was 14.08 seconds. All
2,000 limited calls returned SAT. No exhaustion query succeeded, and no
complete-catalog or full-board result is claimed.

## Exact finite model

The input starts from the original northwest quadrant oracle: 900 internal
placements, 252 shared interface placements, and exactly one of the 658
three-hole catalog patterns. No pattern or interface assumptions are fixed.
The original 55,257 clauses are augmented with all 3,439 shared-tile collision
pairs on their complete five-cell footprints. Of these pairs, 1,044 overlap
only outside the quadrant and were not excluded by the quadrant's physical
exact-cover clauses. The resulting 58,696-clause CNF has SHA-256
`31abe055e18e836e345b96f9565524d070d56e28a42b625aadefa508c1d28fe4`.

After each SAT witness, the blocker negates the **entire 252-bit shared-tile
projection**, including both selected and absent tiles. Hole flags and private
variables are not in the blocker. Thus differing hole patterns or interior
tilings cannot cause the same boundary profile to be enumerated twice.

## Witness verification

Every witness was independently reconstructed from the ordinary V coordinate
formula. All full footprints stay inside the 35-square and are pairwise
disjoint, including their portions outside NW. Private tiles stay inside NW.
Their union covers exactly 286 of the quadrant's 289 cells, and the three
remaining cells equal both the selected catalog pattern and the model's hole
variables. Every static CNF clause was also evaluated on every full model.

The witnesses select 298 distinct catalog patterns and between seven and
23 shared interface tiles. These are descriptive counts from this solver's
prefix, not unbiased sampling estimates of the complete catalog.

## Files and continuation

`witnesses.jsonl.gz` is a compact complete geometric witness copy (710,845
bytes; SHA-256
`3f92d67a7f575bb08cb283498fb2041b115a60a953a3f0122d7bbcff330f8a25`).
Each line contains the full ordered 252 signed assignment literals, selected
pattern/flag, all selected shared and internal tiles, actual holes, outside
coverage, and validation results. Tile tuples use `(row, column, rowOffset,
columnOffset)`, with offsets 0 or 2; the corresponding official orientation
bits are those offsets divided by two.

`result.json` records source/input hashes, solver version, histograms, and
artifact hashes. `supervisor.json` records the outer bound and clean process
exit. `handoff.json` lists the compact copy plus the separate larger CNF,
exact blocking-clause log, and compressed full SAT assignment stream.
Existing loop, oracle, symmetry, and Lean sources were unchanged.

The data establish **at least 2,000** realizable boundary profiles. The total
catalog size is still unknown: the run stopped immediately at its cap, before
asking whether a 2,001st profile exists. A joining search could use this
verified prefix to seek a constructive packing; excluding all full packings
would require complete catalogs or an equivalent certified coverage argument.
