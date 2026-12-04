# Independent assembly review for MSE 69180

**The assembled pair preserves the four-conjunct Perkel statement and the source derivation of all three solid-contact conditions.** This review checked declaration bodies, certificate indices and finite coverage in the generated files. The preceding proof was rejected on attempt 3. The repaired proof below awaits its own kernel verdict. W06 owns the original construction and geometric certificate.

| Reviewed item | Bytes | SHA-256 |
| --- | ---: | --- |
| [Statement](../submission/statements/mse-69180.lean) | 40,797 | `a9d5a91d18241be40078acff687e109c118dfd6a162482947b776a5998b2ab21` |
| [Proof](../submission/proofs/mse-69180.lean) | 502,167 | `36a3eff60fc36f342ef154f7f323c14f40eb651bd50d66d5273593fc6b394c50` |
| [Assembly manifest](../submission/assembly-manifest.json) | | `8d3af46edf9197cac305d2b0bb48709c2090c67bd7ce112770332db376791e5b` |
| [Assembler](../packaging/assemble_submission.py) | | `1205d06b5c77f38dccb3f6774dd16ea3a509add8c6e314d5402659170d648636` |

## Statement and proof partition

Reversing the catalogue’s 19 `String.ofList` character-list encodings reproduces the previously reviewed 40,235-byte statement exactly, with SHA-256 `14a0cff59bf9e7e9bca94db7b7634c329c78bfdc02c20b25006355648aba39c0`. The public goal requires the same witness to satisfy `GoldenLattice`, `Combinatorial`, `GeometryValid` and `SolidSafe`. The statement contains the source’s fixed families, rotations, connector and faces. Its sole theorem is the registered existential goal with the expected statement placeholder.

The byte-level reversal below recovers the baseline on which an independent comparison accounted for 978 source declarations and variable commands across all 12 modules. It compared namespace-qualified declaration bodies after removing comments and resource-option lines, normalizing whitespace, and reversing the one string encoding. The output adds exactly two theorem declarations, the public `main` and `OMA.solution`. The latter imports the registered statement and proves its exact type with `exists_perkel_model`. Witness coordinates, labels, rods, world-space meshes, finite certificate tables and all source theorem proofs occur on the proof side. No source declaration was dropped. The proof introduces no `sorry`, `admit`, `axiom`, `unsafe` or `native_decide`. The assembler scopes `maxRecDepth` and `maxHeartbeats` to declarations in the affected proof components. The public statement has no resource-option setting.

The repaired proof’s Git blob is `a5913f6dd221050f621483fe421158dba166ea15`. Removing the single 36-byte line `set_option maxHeartbeats 2000000 in` immediately before the declaration of `Data.worldMeshes` reproduces the entire rejected 502,131-byte proof, SHA-256 `882f404cf108fbeeb13fc13f99cbf820040567310cf17aaec53ed321b1c60224`. The public statement and all 12 raw module digests match the preceding assembly. The repair increases only the elaboration budget for this one table literal.

Starting from that preceding proof, the independent reversal reproduced all 503,453 bytes of the previous proof (SHA-256 `4106ddabf87e290796ab789ac0720ec34cd26a461663c842567c389ea141e14a`) with three changes.

1. In the incident component, restore `private theorem` for 43 attachment leaves, 107 incident-row leaves and 43 coverage leaves. All 193 names, proposition types and proof bodies are identical.
2. In the projection component, restore `private theorem` for 80 cache leaves and 76 coverage-row leaves. The 156 closed proofs keep the same types, proof bodies and indices. Both forms are private, proof-valued Lean declarations.
3. Restore the former eight hypotheses of `coverByChunks` and the former final step. The new hypotheses prove `PairCheck i j ∨ related witness i j` in each column interval. With `¬related witness i j` supplied by `CoverageRow`, Lean’s `resolve_right` yields the required `PairCheck i j`. This proves the original implication on the original 228 columns. The packed selectors, `PairCheck`, `CoverageRow`, range bounds, general soundness statements and public goal retain their previous bytes.

The same projection reversal independently reproduced the previous raw `ProjectionChecks.lean` source, SHA-256 `7f818de2f63be1343779f8152309be76a8dd87715d57aba361b31a2abce7a176`. The current raw source is `3375f145f88cc718aba1424b1e23d6440982e98ed2a597ae8510b93ac6bfbb35`. The previous proof also reverses exactly to the older 501,877-byte `406ca69d…` proof by removing `+kernel` on 193 incident proofs and restoring inferred array/index arguments in two rewrites.

## Checker evidence

The local official checker accepted compilation of the unchanged 40,797-byte statement. Its receipt explicitly calls for human review of the translation. The audit lists `sorryAx` for the prescribed statement placeholder. The separate incident-component run exited 0 on the original source `3b465b92f2240c9314efd586d1ad16065a51c647a07a482b01c6a62f32b6f477`, taking 381.32 seconds and peaking at 3,274,912 KiB. It checks all 342 attachments and 855 shared-connector rod pairs. The first three runs used the 502,131-byte predecessor. The first run stopped during prerequisite compilation with 23 MiB of workspace space available. The second returned the official verdict `fault` while building the required statement import. Neither of those two runs reached `OMA.solution`. [First attempt diagnosis](../verification/official/attempt1/diagnosis.json) · [Second attempt verdict](../verification/official/attempt2/proofs.verdict.json) [Statement verdict](../verification/official/statements.verdict.json) · [Incident compiler receipt](../verification/incident-checks-compiler.json) · [Frozen proof input](../verification/official/attempt3/proofs.sha256)

Attempt 3 reached the 502,131-byte predecessor with SHA-256 `882f404cf108fbeeb13fc13f99cbf820040567310cf17aaec53ed321b1c60224` and returned **rejected, does not compile** after 724.22 seconds. The checked declaration was `OMA.solution : type_of% @OMA.S_mse_69180.main`. The pinned checker was `271f40e28ba4df7fa86e8dcaac21c66f0147f7a4`, using Lean 4.33.1, Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. A separate first-error run identifies the default 200,000-heartbeat limit during elaboration of the `Data.worldMeshes` literal at line 617. The official receipt’s truncated log shows later socket checks stuck on `witness.meshes`. The checker permits `propext`, `Classical.choice` and `Quot.sound` for proofs. It produced no axiom list for the rejected declaration. [Attempt 3 verdict](../verification/official/attempt3/proofs.verdict.json) · [First-error reproduction](../verification/official/attempt3/first-error.log)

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
