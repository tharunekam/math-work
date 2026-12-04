# Independent assembly review for MSE 69180

**The assembled pair preserves the four-conjunct Perkel statement and the source derivation of all three solid-contact conditions.** This review checked declaration bodies, certificate indices and finite coverage in the generated files. A full Lean kernel verdict for the assembled proof remains pending. W06 owns the original construction and geometric certificate.

| Reviewed item | Bytes | SHA-256 |
| --- | ---: | --- |
| [Statement](../submission/statements/mse-69180.lean) | 40,797 | `a9d5a91d18241be40078acff687e109c118dfd6a162482947b776a5998b2ab21` |
| [Proof](../submission/proofs/mse-69180.lean) | 503,453 | `4106ddabf87e290796ab789ac0720ec34cd26a461663c842567c389ea141e14a` |
| [Assembly manifest](../submission/assembly-manifest.json) | | `17e0d0be9a4d89e0633aeb0906bc340b8090f61ff757c5a2f997eb00c47c41b1` |
| [Assembler](../packaging/assemble_submission.py) | | `dfd69988e52b05b2db78e8d9fa715a748cbae85295936b10fa48d8972f992103` |

## Statement and proof partition

Reversing the catalogue’s 19 `String.ofList` character-list encodings reproduces the previously reviewed 40,235-byte statement exactly, with SHA-256 `14a0cff59bf9e7e9bca94db7b7634c329c78bfdc02c20b25006355648aba39c0`. The public goal requires the same witness to satisfy `GoldenLattice`, `Combinatorial`, `GeometryValid` and `SolidSafe`. The statement contains the source’s fixed families, rotations, connector and faces. Its sole theorem is the registered existential goal with the expected statement placeholder.

An independent comparison accounted for 978 source declarations and variable commands across all 12 modules. It compared namespace-qualified declaration bodies after removing comments and resource-option lines, normalizing whitespace, and reversing the one string encoding. The output adds exactly two theorem declarations, the public `main` and `OMA.solution`. The latter imports the registered statement and proves its exact type with `exists_perkel_model`. Witness coordinates, labels, rods, world-space meshes, finite certificate tables and all source theorem proofs occur on the proof side. No source declaration was dropped. The proof introduces no `sorry`, `admit`, `axiom`, `unsafe` or `native_decide`. The assembler scopes `maxRecDepth` and `maxHeartbeats` to declarations in the affected proof components. The public statement has no resource-option setting.

The earlier 501,877-byte proof `406ca69da8f4d258afc424a969df42df39c97388a5d233aafe35856b7043400c` was also recovered byte-for-byte from the reviewed proof. Reverting 193 incident leaves from `decide +kernel` to `decide` and restoring the inferred arguments in two `getElem!_pos` rewrites gives the earlier digest. These edits change proof elaboration and leave all propositions intact.

## Evidence for each solid-contact condition

| Witness obligation | Source derivation in the proof |
| --- | --- |
| Disjoint unrelated pieces | `range_sound` lifts vertex bounds to real convex hulls. `range_gap_sound` converts the strict gap on a shared axis to disjointness. `pair_check_sound` checks that the selected ranges belong to the required objects. `coverage_sound projection_cache_valid projection_coverage_rows` covers both orders of every unrelated pair. |
| Correct rod-to-connector contact | `attachments_checked` covers 171 rods and both endpoints of each. `attachment_at_sound` proves that the rod and connector intersection equals the full chosen socket polygon. `attachments_witness` supplies all 342 conclusions. |
| Contact between rods sharing an endpoint | `incident_rows_checked` covers 855 plane records. `localCoverage_sound` converts each short lookup to a member of the global record table with the correct vertex and rod indices. `incidents_sound` covers both rod orders and each shared endpoint. `incidents_witness` places the whole intersection in the shared connector. |

`solidSafe_witness` supplies all three conditions above. `exists_perkel_model` then combines it with `goldenLattice_witness`, `combinatorial_witness` and `geometryValid_witness`. The kernel check of each leaf is a prerequisite to the final theorem’s acceptance. [Integration source](../lean/FinalCertificate.lean)

## Projection data and finite coverage

I decoded the packed arrays from the **generated proof**. Its 60 range blocks contain the same ordered 1,909 records as both W06’s flat Lean table and its frozen JSON. The first 59 blocks contain 32 records each and the last contains 21. All 112 normals agree. For each nonincident pair, both five-bit local indices resolve to in-bounds records for the correct objects and the exact axis from the original signed axis list. Comparing the golden-integer endpoints reproduced all 24,681 signed strict gaps. The 1,197 related pairs have zero packed fields and are handled separately by the attachment and incident lemmas. The normalized ordered range digest is `da2697cc9abaab3386a1cd05953d8663393276ba419431ae4f0e0c61cd8ce70a`. [Encoding receipt](../verification/projection-encoding-fidelity.json)

The 80 cache leaves collectively span indices 0–1,908. The 76 three-row leaves span all 228 objects. Each row checks seven 32-column chunks followed by four columns, covering columns 0–227. The incident leaves cover all 171 attachment indices, all 855 plane-record indices and all 171 local-coverage indices. Thus packing and range partitioning introduce no unchecked category of physical pair.

The interpretation remains tied to the named 2011 families, this explicit stock-operation construction and the 2018 meshes matched to vZome core 0.14.0. The exact historical binary and mesh equivalence remains unverified. AlexxRussell’s earlier queued pair retains filing priority. This review authorizes no duplicate submission. [Source review](completion-source-review.md) · [Input digests and independent checks](completion-source-evidence.json) · [Earlier submission](https://lefttosolve.com/api/submissions/3d9e2b1472b5d5d9ed2d132e)
