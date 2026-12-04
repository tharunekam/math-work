# Physical slots and the standalone corner CNF

The replay connects the actual bytes of rows 1–53,840 in the archived corner-catalog CNF to the 35×35 physical placement convention in the pinned formal statement. Local tile variable 1,152 is the last retained placement in lexicographic (anchor row, anchor column, row-arm bit, column-arm bit) order. This ordering differs from the strengthened C3333 formula, which allocates shared tiles first. Each replayed record contains both ID systems and all five physical coordinates.

The earlier published catalog audit checked its generator’s incidence rows using independently constructed geometric footprints. The separate C3333 concrete audit mapped formal slots into the strengthened formula. This companion independently enumerates all 4,356 formal slots, joins the 1,152 that meet NW to the existing q0 tile map, and streams the saved corner DIMACS lines from the compressed archive. It reproduces their literal order, signs, multiplicity and line endings without running either generator.

Of the retained placements, 900 lie wholly within the 17×17 region and 252 cross its boundary. The full footprints reach 72 additional cells. The 53,840 incidence rows comprise 289 positive NW coverage clauses, 5,120 NW tile–hole exclusions, 45,614 NW tile–tile exclusions and 2,817 exterior tile–tile exclusions. There are 1,044 distinct tile pairs whose only overlap lies outside NW.

For example, local tiles 62 and 64 correspond to physical slots (0,15,0,1) and (0,15,1,1), and to strengthened q0 variables 2 and 4. They meet only at (0,17), (1,17), and (2,17). Selecting these two tiles and setting every NW hole bit from their actual covered cells falsifies exactly incidence rows 583, 1,822 and 5,135. Each contains the clause `-62 -64 0`.

For a disjoint family of the retained tiles, assigning its tile indicators and its true NW holes satisfies the prefix. At each NW cell exactly one incident tile or hole bit is true. At each exterior cell at most one tile is true. Conversely, every satisfying prefix assignment selects pairwise disjoint whole placements and specifies exactly their NW holes. A full-board packing gives such an assignment by retaining every placement that meets NW.

Run `python -B verify.py` from this directory for the receipt. Use `--tile-id 62` for one mapping, or `--crosswalk-jsonl` for all mappings in local ID order. The 1,152 compact JSON lines hash to `d33d3cddd51e0d656ad31fe956ddeb788908b4162187007e6d6653ac596cf8e4`. The prefix is 673,890 bytes and hashes to `8dbeff51751629c9336a7547a12834d595c3d2e1217b42197e5dac66b9c92fa2`.

This is a finite Python replay. Rows 53,841–55,857 belong to the cap-3 counter and rows 55,858–56,519 to the catalog blockers. The complete CNF digest is checked here, while the semantics of those two later slices and the UNSAT certificate have separate evidence. Original-namespace Lean acceptance of this physical-to-archived-CNF connection remains open.
