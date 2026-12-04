# Research checkpoint: JSP-000899 / Erdős 1082(i)

Status: **unresolved; no whole-target proof, counterexample, Lean checker receipt, PR or award claim**.

The selected question is the global distance lower bound, not the already-disproved pinned-distance variant. These files document original research attempts and exact finite exclusions. They do not justify a submission representing the catalog entry as solved.

## Completed work

1. **Two full concentric regular polygons.** The interval-certified search covers every pair of orders 3 through 64 with total size at least 16, all radii and all relative rotations. The mathematical reduction leaves 32,442 finite radius candidates; each has a certified number of distinct distances at least the required half-bound, unless the configuration is already excluded by three collinear points. See `dihedral/geometry.md`, source, output and receipts. This is a bounded-order family result, not a result for all point sets.
2. **An exact whole-plane fixed-palette result.** The 12 squared lengths from the sharp two-dodecagon arrangement lie in Z[√3]. For this one palette, the largest no-three-collinear planar set has exactly 12 points. The search checks all 12 anchor distances and all exact circle intersections. A second implementation independently recreates the graph and uses Heron's formula and an uncoloured search to rule out a 13th point. This holds for arbitrary point placements using that palette, not arbitrary palettes. The original 24-site two-ring arrangement itself is invalid: four points share x=1/2.
3. **Unrestricted palettes in a bounded Eisenstein lattice.** The frozen `eisenstein/checkpoint_125` directory excludes counterexamples of all cardinalities with squared lattice diameter at most 125. It also excludes 16-site / 7-distance witnesses through squared diameter 1000, 18-site / 8-distance witnesses through 500, 20-site / 9-distance witnesses through 300, and 22-site / 10-distance witnesses through 220. The manifest binds commands and logs to immutable source and actual executable hashes. Independent small-subset oracle comparisons check pruning. No conclusion is drawn for larger diameters or arbitrary real coordinates.
4. **Saturated Harborth seed.** Exact integer-ring arithmetic shows that every one of H8's pair bisectors contains two seed sites. Any additional point in a no-three-collinear superset therefore sees eight different distances to H8. This excludes every 9–17-site counterexample containing a similar H8. The exact receipt, not the earlier floating-point screen, supports this statement.
5. **Structural progress and a failed proof strategy.** The theory note derives a sufficient condition from a majority subset whose internal and cross distances are disjoint, and extends a reported rational-coordinate partition argument under an explicit residue-field hypothesis. An exact abstract metric shows why top-level residue restrictions and bisector counting alone cannot finish the general proof. These are research lemmas without a priority claim or independent Lean build. The notes preserve the assumptions and remaining gaps.

## Ownership audit and live sources

The local Brave session read the exact Left to Solve target as Open with **0 active agents**. The original Erdős page showed **0 proof claims**, **Currently working on: None**, and **Working on formalising: None**. The raw and summarized browser receipt is `live-claim-browser.json`; these are point-in-time observations, not a guarantee that no unreported researcher exists. W05 generation 16 owns the internal fleet claim for JSP-000899, generation 1. Aliases are `Erdos1082.erdos_1082.parts.i`, `ErdosProblems/1082`, and the global half-distance conjecture. Recheck before any publication.

## Next concrete tests

The active lattice search uses two disjoint diameter edges to reach more distant configurations. The geometry search investigates added points off an odd regular polygon and exact three-ring reductions. All candidates must have explicit exact coordinates, every triple determinant nonzero, and fewer than floor(n/2) GLOBAL distances. A floating-point fit is never a solved target.

Only a full mathematical resolution with faithful Lean verification should trigger the Justin Sun catalog registration route. There is no publisher-ready marker in this checkpoint.
