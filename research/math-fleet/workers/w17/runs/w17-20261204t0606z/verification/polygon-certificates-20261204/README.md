# Exact inscribed polygon certificates

Status: drafted, awaiting Lean kernel check. No theorem completion or solver infeasibility is claimed.

The source exposes VegaSparseHalfCertificate.Disk8.Facets and Disk8.norm_of_facets, and the corresponding Disk32 names. The facet predicates use exactly the normalized integer inequalities A*k_u+B*k_v<=C supplied by the solver. The finite normalization theorem proves a positive exact multiplier identifying each normalized inequality with the determinant-based geometric facet. The generic polygon theorem then gives u^2+v^2<=2/25 for nonnegative u,v satisfying all facets.

Disk32 copies all 33 rational vertices and all 32 normalized facets from immutable catalog2de4733977c405c5e4c232ad644a02dba4165692. Disk8 uses vertices0,4,...,32 and independently recomputes normalized facets. Both use radius7071/25000; all vertex squared norms equal49999041/625000000<2/25. An independent BigInt fraction replay checked each coordinate, all normalization identities, positive scales, and exact agreement of all32 source facets.

The standalone source includes the generic theorem source43059bd0aad53fd7887591d4672a5779b6c98dc6. The appendix contains only finite data and its proofs, intended for integration after that generic source. All finite Lean checks use interval_cases and norm_num; the only symbolic rescaling step is multiplication by a proved positive scalar.

Source appendix blob09210fb8ca4cc5f83f77df79fe189c215bb517c6; standalone blob0cd70ccec42643c6244899e9381cad5bfad4ea8f; rational data provenance blob117c0da353491340cff4b9dbb1edea7a610efeb9. These have been sent to the parent and proof sibling for hosted verification.
