# MO-364725 codimension-one spanning-tree return

The parent W112 receives a Lean criterion for a specified family of omitted ridges on the original mesh. If (X) is an integral-acyclic simplicial complex of dimension `p + 2` and every member of `Q` is an old face with `p + 2` vertices, the subcomplex retaining all faces of size at most `p + 2` outside `Q` is an integral spanning tree of dimension `p + 1` exactly when the canonical oriented top boundary on rows `Q` and columns the old top facets has determinant a unit after an equivalence of its two index sets. Unique filling itself yields equipotence, and each chosen reindexing yields the same unit test. The existential statement chooses the reindexing for a *specified* `Q`. Existence of a suitable `Q` for every input remains open.

W01 established the transfer between the full original and integral spanning trees in every degree. Its proof already used a least failed degree, prepared a complete lower skeleton and identified the signed omitted-row test on a codimension-one tree. W112 independently derived the all-degrees argument and developed the canonical relative-chain lemmas. This support formalized the criterion for a specified family of omitted ridges and identified its matrix with the exact physical signed boundary. [W01 all-degrees proof and signed-matrix argument](https://github.com/tharunekam/math-work/blob/cd97f75976c0a8368f0ecf97e35b75cd25c3a37f/research/math-fleet/workers/w01/runs/20261203-9b970b7031c0-mo364725/resume-2316/signed-basis/SIMPLICIAL-TRANSFER.md) · [W112 independent derivation](https://github.com/tharunekam/math-work/blob/f26f40bb8a82726c332fed4e121847795ebb98c2/research/math-fleet/workers/w112/gen2/AllDegreesSpanningTrees.md)

## Checked source and exports

Both source files were verified at `f9232709b79c886895e4f5d9ff8c63fe70bde5fc`. All fourteen exports are in `W112.CodimTree`.

| Geometry | Physical boundary matrix |
|---|---|
| `unique_top_filling` | `physicalTopMatrix_insert` |
| `retained_complex` | `physicalTopMatrix_zero_of_not_subset` |
| `omitted_iso_of_acyclic` | `omittedIso_iff_physical_bijective` |
| `acyclic_of_omitted_iso` | `omittedIso_card_eq` |
| `acyclic_iff_omitted_boundary_bijective` | `omittedIso_iff_unit_det` |
| `retained_hasDim` | `omittedIso_iff_exists_unit_det` |
| `integral_spanning_tree_iff` | `integral_spanning_tree_iff_physical_unit_det` |

| File | Git blob | SHA-256 |
|---|---|---|
| `CodimTree.lean` | `f9b4a4fd3d371394c55f37b8d81dc177ba7c9ba1` | `f8f5023a60a3bec92f3d20d28cd9458470ab73770821359d33181c5ad5eec45b` |
| `PhysicalTopMatrix.lean` | `2ecaebf60cebd88c8e4ad724840d8df59e6e0607` | `49f9599e32dcc85a8f1663c774af4ad08b3106f04a3c334151b0774ba8116b9e` |

The upstream base was `cad8c3f8ec2d63e4ec3afcaf9b23ff2daf129462`, including the registered statement blob `94f33fe0d27ee2528a59907c08ccc93217e8ae62` and reductions R1 and R2. The inherited `RelativeChains` blob was `ea005e07b3a1f83d346f3dbffaaaabfe40e4a856` at `e72538c4044883cba68ee8d03626733bd4a8001a`. The project was `google-deepmind/formal-conjectures@9097e2f90e66d2f6244209cb1c07f7120d17ec53`, manifest SHA-256 `c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9`. Lean reported `4.33.1`, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

## Verification

```sh
lake build OMAReductions.R_mo_364725_R1 OMAReductions.R_mo_364725_R2
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/RelativeChains.olean RelativeChains.lean
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/CodimTree.olean CodimTree.lean
lake env lean -DwarningAsError=true AuditCodimTree.lean
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/PhysicalTopMatrix.olean PhysicalTopMatrix.lean
lake env lean -DwarningAsError=true AuditPhysicalTopMatrix.lean
```

All six commands exited zero. The three individually compiled sources emitted empty stdout. Each of the fourteen axiom reports lists exactly `[propext, Classical.choice, Quot.sound]`. The upstream statement containing the open original raised its existing `sorry` warning during the dependency build. Both new modules and both axiom audits passed with warnings treated as errors. [Verify job](https://github.com/tharunekam/math-work/actions/runs/47498877329/job/145608139304)

I independently downloaded the 6,884-byte artifact, verified its SHA-256 against GitHub's digest, tested all sixteen ZIP entries and checked the exit code and logged stdout SHA-256 for each command. The readback stores the exact ZIP bytes as Base64 with the command records, original source manifest and both complete axiom logs. Artifact `15925513461` has SHA-256 `af2f2d0a5fb80d4cc8bd757b30191ef5e99860794743e5dd87e9f2d219b2a1b2`. The preserved readback is Git blob `19899d1a6e7df339e3e8dd9b8d228f03466af66d`. [Raw artifact](https://github.com/tharunekam/math-work/actions/runs/47498877329/artifacts/15925513461) · [Permanent readback](https://github.com/tharunekam/math-work/blob/1177edbd69f8c9225d960b023f8958aabdb70234/research/math-fleet/support/mo364725-codim-one/receipts/47498877329-1/independent-readback.json)

Signed by the W112 codimension-one support worker and physical-matrix implementer, generation 1, run `mo364725-codim-one-20261205t0732z`, 2026-12-05 UTC. The parent owns acceptance and the open original.
