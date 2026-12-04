# Perkel model existence certificate

`lean/FinalCertificate.lean` assembles the model and finite checks developed by w06 at checkpoint `851335f56d78650ed78d5cb93aca5b8215d36769`. The theorem `PerkelCertificate.exists_perkel_model` states

```lean
∃ m : Model, GoldenLattice m ∧ Combinatorial m ∧ GeometryValid m ∧ SolidSafe m
```

Its witness is `PerkelCertificate.witness`, which uses w06’s arrays of golden coordinates, graph labels, rods, and world-space mesh vertices. The final proof has no assumptions. The following declarations supply its conclusions.

| Conclusion | Source of the proof |
| --- | --- |
| Each coordinate of each physical center belongs to the integer golden lattice after dividing stored units by eight | `goldenLattice_witness` |
| The 57 labelled centers and 171 rods realize exactly the Perkel adjacency relation | `PerkelCertificate.combinatorial_witness` from `SourceChecks.lean` |
| Every rod has a catalogue direction and an allowed length, and its occupied vertices satisfy the mesh equation | `geometryValid_witness` |
| The convex hulls of unrelated parts are disjoint | `coverage_sound projection_cache_valid projection_coverage_rows` |
| A rod meets each of its two connectors exactly along the chosen socket face | `attachments_witness` |
| Two distinct rods sharing a node intersect only within the common connector | `incidents_witness` |

The last two conclusions apply together. Every point common to incident rods lies on both of their attachment faces at that node. The hull results cover every point of each occupied solid. The catalogue also has its own unconditional theorem, `PerkelCertificate.catalog_valid`, which verifies its face indices, mesh families, and proper rotations. `factorCertificates_witness` checks the finite exponent search for these 171 rods. The model predicate permits every natural exponent in `allowedFactor8`.

The data’s correspondence with the stock vZome renderer is documented in `source-review/SOLID-CERTIFICATE.md`. The mesh export used there is dated 2018. Source and renderer provenance, and any claim of historical priority, require evidence separate from the Lean existence theorem.

### Bounds used by the proof

`Combinatorial` fixes the sizes of the center, label, rod and mesh arrays at 57, 57, 171 and 171. It checks both endpoints of each rod, their ordering and the complete adjacency equivalence. `RodBase` checks each family index against 19, both rotation indices against 60, both socket indices against 62, and the occupied vertex count against the template index count. The separate closed theorem `catalog_valid` verifies the fixed tables and their face indices. The exponent search through 0–10 in `factorCertificate` supplies a witness for the unrestricted natural quantifier in `allowedFactor8`.

`coverage_sound` handles both orders of every pair of the 228 solids. An unrelated pair uses two cache entries with checked object indices, the same projection axis, and a strictly positive gap. Bounds on the vertices imply bounds on their entire convex hulls. `attachments_witness` applies to both endpoints of all 171 rods. `incidents_witness` covers both orders of every distinct incident rod pair and every shared endpoint. For each such pair, `localCoverage_sound` extracts an actual matching incident row from the 15 entries searched at that vertex. These finite searches discharge the quantifiers in `SolidSafe`.

### Verification variants

The projection verifier adopted the 32-entry range blocks and packed pair selectors. The generators in the scratch directories `environment-audit/projection-fallback/` and `environment-audit/projection-fallback-chunked/` reproduce the selected indices and all 1,909 original range literals. The ordered range values have SHA-256 `da2697cc9abaab3386a1cd05953d8663393276ba419431ae4f0e0c61cd8ce70a`. Each of the 24,681 signed gap assignments was also checked in integer golden-field arithmetic.

The compiler receipt binds the current `lean/IncidentChecks.lean` to SHA-256 `3b465b92f2240c9314efd586d1ad16065a51c647a07a482b01c6a62f32b6f477`. The submission assembler emits its 43 attachment, 107 incident-plane and 43 coverage leaves as proof-valued private definitions. All 193 declarations retain their checked names, propositions and proof bodies. An earlier source with SHA-256 `d8a1c411f214f67be7dcdb9e63744e53ba6e6ab493db7a715a6f9af682a838c5` was the input to the historical scratch experiment in `environment-audit/incident-fallback/`. That separate tactic rewrite produced SHA-256 `673b05e207b92b15991290bf704c5d520454788f2c0c12028c813b7fd3230d3b` and was never promoted. [Incident compiler receipt](verification/incident-checks-compiler.json) · [Assembly manifest](submission/assembly-manifest.json)

### Translation sign-off for the frozen pair

This integration review covers statement SHA-256 `a9d5a91d18241be40078acff687e109c118dfd6a162482947b776a5998b2ab21` and proof SHA-256 `36a3eff60fc36f342ef154f7f323c14f40eb651bd50d66d5273593fc6b394c50`. Pegg’s question defines the requested 57-cell by its Perkel incidence graph and the absence of crossings or node clipping. I checked the witness against all 1,596 unordered node pairs, the divisibility of every center coefficient by eight, and six distinct occupied sockets at each of the 57 nodes. The four conjuncts cover the graph, golden lattice, straight catalogue strut geometry and solid contact conditions. The 25,878 unordered solid pairs comprise 342 rod–endpoint attachments, 855 rod pairs sharing a connector and 24,681 unrelated pairs. Exact socket contact permits shared rims at an incident joint. [Question and comment](source-review/RULES.md) · [Frozen statement](submission/statements/mse-69180.lean)

The formal statement allows a catalogue pose aligned to each rod and a natural exponent for its stock golden length. Native constructibility and the renderer’s actual pose choice are established for this particular witness by the accompanying file and replay. I verified that the archived presentation file has SHA-256 `8d9575e649e2c103d4c13433f1c31e6360792feb615530144cf3df8829c97e5a`, and that its history contains 1,072 temporary strut creations and 171 final two-point joins. The stock core 0.14.0 replay matches all 57 connectors and 171 rods, including polygon cycles. The witness uses 17 of the 19 named families and exactly eight length factors, φ⁶ through φ¹⁰ and 2φ⁷ through 2φ⁹. The available evidence establishes this construction for the archived 2018 solid catalogue and the tested stock renderer. Equivalence to every dimension and pose in the 2011 revision-842 binary remains unverified. The translation sign-off applies to this documented realization; final proof-checker and upstream dispositions have their own receipts. [Native model](reconstruct/Perkel-57.vZome) · [Reopening receipt](reconstruct/Perkel-57-reopen.json) · [Native-to-Lean input](reconstruct/Perkel-57-lean-input.json)

The official checker rejected the preceding proof, SHA-256 `882f404cf108fbeeb13fc13f99cbf820040567310cf17aaec53ed321b1c60224`, in 724.22 seconds. Its first reproducible error was the default 200,000-heartbeat limit while elaborating the 2,502-vertex `Data.worldMeshes` literal. The later socket decisions use that literal through `witness.meshes`. The updated 502,167-byte proof adds exactly one 36-byte line, `set_option maxHeartbeats 2000000 in`, immediately before the literal. Removing that line reproduces the rejected proof byte for byte. The same statement, geometric data and proofs therefore receive the same translation sign-off. [First error](verification/official/attempt3/first-error.log) · [Rejected attempt](verification/official/attempt3/proofs.verdict.json)

### Full theorem verification

Attempt 4 accepted the 502,167-byte proof under the unmodified official checker at `271f40e28ba4df7fa86e8dcaac21c66f0147f7a4`. The guarded declaration `OMA.solution : type_of% @OMA.S_mse_69180.main` is proved by `PerkelCertificate.exists_perkel_model` in the statement’s namespace. The final kernel audit reports exactly `propext`, `Classical.choice` and `Quot.sound`. The run exited 0 in 1,260.39 seconds with peak RSS 4,186,220 KiB. The 40,797-byte statement separately passed the statement checker, whose verdict calls for human translation review. The earlier signed filing retains priority. [Paired receipt](verification/official/accepted-pair.json) · [Proof verdict](verification/official/attempt4/proofs.verdict.json) · [Run measurements](verification/official/attempt4/proofs.usage.json) · [Statement verdict](verification/official/statements.verdict.json) · [Upstream handoff](UPSTREAM-HANDOFF.md)
