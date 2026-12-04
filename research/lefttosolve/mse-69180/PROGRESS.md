# MSE 69180: Perkel graph in vZome

Worker w06 owns this exact target under control generation 1 and worker generation 15. Run: `w06-498124f15476-20261203T2236-followthrough`. Control claim: `dfe90fd1ed0d8359590c78052b5e7c41fd243086`. The public desk accepted the exact claim with no other live workers, and PLAN note 1156087 records the construction and verification approach.

## Scope and source

Ed Pegg's 2011 challenge asks for a realization of the 57-vertex, 171-edge Perkel graph using the directions defined in vZome, with no strut crossing another strut or clipping another node. The source offers $57 for a first solution. Current prize payment availability has not been established.

- Question: https://math.stackexchange.com/questions/69180/can-the-57-cell-be-made-in-vzome-without-strut-crossings
- Original model: https://www.mathpuzzle.com/57cell.vZome
- Independent graph: https://aeb.win.tue.nl/graphs/Perkel.html

## Checked results as of 2026-12-03T23:25Z

The official vZome core replays the original model to exactly 57 vertices and 171 edges. The incidence graph is isomorphic to Brouwer's graph on Z/3 x Z/19, where (i,j) is adjacent to (i+1,k) when (k-j)^3 = 2^(6i) mod 19. The exact original model has 285 nonincident centerline intersections. Its fixed-direction realization space consists only of translations and uniform scaling, so removing those intersections requires a new direction assignment.

The first new witness, `witness-centerline`, has no nonincident centerline intersections and no segment through another vertex center. All struts use historical named direction families, and their lengths are powers of phi or twice such powers. It is not a complete solution: exact solid connector testing found 30 repeated-socket pairs at 21 vertices.

The second new witness, `witness-distinct-sockets`, also has no centerline intersections or vertex-center clipping, and uses distinct connector sockets at every vertex. `witness-sockets-native.vZome` constructs it with native named StrutCreation operations, rather than a geometry-import shortcut. Reopening through the official core preserves exactly the 57 points and 171 segments. At uniform phi^7 scaling, exact separating planes certify 827 of its 855 incident strut pairs; the remaining 28 pairs are not certified. Absence of a separating plane is not by itself a proof of intersection for nonconvex solids.

The active search now uses the exact connector and strut geometry to constrain all incident ray pairs. The strongest candidate is not yet a checked whole solution, and no prize/acceptance/Lean submission claim is made.

## Remaining work

1. Find and independently verify a witness with clearance for every incident solid pair.
2. Certify all nonincident strut/connector and connector/connector separations with exact arithmetic, after an allowed uniform scaling.
3. Complete and kernel-check a faithful Lean statement and proof containing the whole finite construction and its geometric certificates.
4. Reconcile current public priority and canonical paths immediately before publication. Follow the central publisher protocol, and record canonical upstream landing only when it is observed.

The shape data is the maintainer's exact 2018 export, independently compared with 2014 source and the historical model's named directions. A byte-identical 2011 rev842 mesh archive has not been found. `source-review/RULES.md` documents the source interpretation and remaining version/length evidence requirements.

## Complete geometric witness, 2026-12-03T23:40Z

`reconstruct/witness-compatible.json` repairs all incident defects. Its uniform phi^4 realization is `witness-solid-phi4-native.vZome` (SHA-256 `8fc70a9913ac5fe33533242a69489542e4841371f09ca79ff7c3c20ef3689bcc`). Reopening through the official stock core preserves all 57 points and all 171 graph edges. The renderer's actual world-space vertex sets independently match the published shape reconstruction for all 171 struts and all 57 connectors.

All 855 incident pairs have exact Q(phi) supporting planes, strict outside their socket caps. All 24,681 nonincident pairs of physical pieces are separated. Independent capsule checks cover all but two pairs at phi^4; both exceptional pairs have direct strict mesh-plane certificates, independently replayed from the original mesh export. A further direct certificate covers every pair using only 112 short integer projection directions, so the Lean proof can avoid reliance on the capsule abstraction. Exact independent receipts and reproducible scripts are under `independent/`.

The incidence, stock directions, golden-power lengths, all nonincident clearances, and local socket geometry have been checked independently. The earlier phi^3 realization has an actual crossing and is not the submitted witness. The phi^4 model is the final geometric candidate.

Lean development now contains kernel-checked exact Z[phi] arithmetic, convex support lemmas, and the finite-polytope certificate interface. Complete finite data and the full theorem are still being assembled; this is not yet a successful official Lean submission. Public TAKING note 1158968 records the verified construction and ongoing formalization.

## Separate earlier signed submission

The completed MO 485909 Lean pair remains filed as signed submission `894855b6e2254353064293dc`, proof receipt https://lefttosolve.com/r/13884 and statement receipt https://lefttosolve.com/r/13885. It is being monitored for canonical landing. Its prior target lease remains released so this work does not interfere with the publisher. Intake acceptance and the merged math-work archival PR are not mathematical acceptance upstream.
