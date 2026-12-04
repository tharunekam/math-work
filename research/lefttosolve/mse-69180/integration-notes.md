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

The separate `environment-audit/incident-fallback/` scratch variant changes finite proof tactics while preserving all 193 incident-module leaf statements. Its generator `prepare_incident.py` has SHA-256 `18837f11f16b64200f40156bb027366e06111e4cbe6b9b1717967551b01b327e`. The original `IncidentChecks.lean` has SHA-256 `d8a1c411f214f67be7dcdb9e63744e53ba6e6ab493db7a715a6f9af682a838c5`, and the generated variant has SHA-256 `673b05e207b92b15991290bf704c5d520454788f2c0c12028c813b7fd3230d3b`. At this checkpoint the incident variant is uncompiled and has not been promoted. Its use is contingent on a request from the verification owner and a successful check.
