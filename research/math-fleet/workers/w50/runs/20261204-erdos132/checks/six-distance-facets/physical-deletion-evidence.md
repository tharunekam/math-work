# Physical deletion reductions for Erdős 132

The canonical target is the upstream statement with Git blob `dbd51d6176978b2a6a89be618e5deb0843295f57`. These files concern the finite conjecture. The independently verified asymptotic conjunct is archived separately on W50.

| Result | Revision or run | Evidence |
| --- | --- | --- |
| Every edge of a duplicate-free site list occurs once when both orientations of its upper-triangular edges are included | `2c41a7b0d91ecc14f8284ee754ff78c4d670aa05` | Official Linux kernel receipt |
| An abstract complete edge colouring at 13 or 14 sites contradicts the stated lower-order deletion histograms | `02d451dee3dd057f38f0c2a7b6b2ba7fa303ee27` | Official Linux kernel receipt |
| Full six-entry spectra of the eighteen listed 12/13-site representatives, including invariance under relabelling | `8dc55ae79095a5d222cceaf92cca5e3d7c5ac244` | Official Linux 21-module receipt |
| Saturated frequency budgets at 12, 14, and 16 sites | `1757151550ad8e65965af074457dc7bdeff80f25` | Official Linux kernel receipt |
| All 32 one-site deletions of the two 16-site seven-distance sets, all full multiplicity vectors, and every 15-site lattice orbit | `3a95320330b051e694203633f24e4bfb0f6a6ba0` | Exact integer autocorrelation and dihedral-orbit replay |
| Independently generated Lean proof of every full lattice-model vector for the fifteen 15-site shapes and two 16-site shapes | [48018937369](https://github.com/tharunekam/math-work/actions/runs/48018937369) | Submitted for native verification |
| Both geometric implementations of the regular-polygon overlap theorem | [48013832713](https://github.com/tharunekam/math-work/actions/runs/48013832713) | Submitted for native verification |
| Canonical deletion averaging and projected 13/14-site contradictions | [48012345856](https://github.com/tharunekam/math-work/actions/runs/48012345856) | Corrected two initial elaboration failures and submitted for native verification |
| Canonical histogram and physical singleton-edge transfers, lattice frequency transfer, and the conditional 16-site boundary | [48021683183](https://github.com/tharunekam/math-work/actions/runs/48021683183) | Submitted for native verification |

In `CanonicalListCounts.lean`, taking a distance fibre of the orientation permutation identifies the list count with upstream `pairMultiplicity` for a whole set or a one-point deletion. `CanonicalMeasuredLabels.lean` transfers finite distance-label frequencies to the original `rareDistances`. `EndpointDeletions.lean` identifies both ends of a uniquely occurring length and shows that deleting either endpoint drops that length. `RegularEndpointBoundary.lean` uses the canonical frequency sum and the rotation-invariant complex chart to reduce the saturated even case to a capped lower-order classification.

For sixteen sites with eight distances, `SixteenFromFifteen.lean` uses the published fifteen-site classification as an explicit hypothesis. Each of seven common lengths would have frequency 17, and the remaining length would have one edge. Its two endpoint deletions would both have fifteen sites, at most seven lengths, and every frequency at most 17. `PhysicalLatticeParents.lean` transfers the at-least-27 unit counts to an arbitrary Euclidean similarity image of every listed lattice parent. Both deletions would have to be regular 15-gons, whose fourteen common vertices force the polygons to coincide. The only publication input is the finite classification itself. [Amit and Claude, v3, theorem 16](https://hexagonmath.org/pdf/2610.00534v3)

The source extensions `RegularOrbitFibre.lean`, `PhysicalAxialRarity.lean`, and `PhysicalRepresentativeBound.lean` are awaiting their first native verification. They express the regular shape via the usual standard-angle orbit, carry three sparse lattice radii over all 81 fourteen-site and 15 fifteen-site coordinate models, and transfer an isomorphic catalogue representative's rare-distance bound to the canonical finite set.

The original geometric classification for arbitrary real planar sites, beyond the verified numeric representatives and these conditional transfers, is an open formal obligation. Sources submitted for grading should be promoted to kernel-verified only after their exact named theorem logs and verified artifact checksums are archived.
