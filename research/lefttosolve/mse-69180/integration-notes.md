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
