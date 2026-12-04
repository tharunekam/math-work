# Exact inscribed polygon certificates

Current appendix: 961532582c749557754a7c49eaa261df52d5e082. Current standalone: 8b83b0f993831bd2cee4d525445c0d5bb7943ca7. The standalone includes generic theorem source43059bd0aad53fd7887591d4672a5779b6c98dc6.

## Verification status

The generic polygon theorem passed hosted run47413349068/job145322454560. In the first combined finite-data check47414662447/job145327064961, Disk8.norm_of_facets printed only propext, Classical.choice and Quot.sound. The combined file exited1 because Disk32.normalization exhausted its default200000 heartbeats and the separate motif catalog had compilation errors. This is not reported as a clean combined-file acceptance.

The current source addresses the concrete Disk32 failure with a local maxHeartbeats2000000 option on that one finite normalization theorem. Its new kernel result is pending. All p/q/scale definitions are explicitly noncomputable to allow real division. These repairs change neither numerical data nor theorem signatures.

## Exact interfaces and data

VegaSparseHalfCertificate.Disk8.Facets and Disk8.norm_of_facets (and their Disk32 equivalents) use exactly the normalized integer half-plane guards A_k*u+B_k*v<=C_k. The normalization theorem proves a positive exact scalar identifying each guard with its raw determinant facet. Given u,v>=0 and all facets, the generic polygon theorem yields u^2+v^2<=2/25.

Disk32 copies all33 rational vertices and all32 normalized facets from catalog2de4733977c405c5e4c232ad644a02dba4165692. Disk8 uses vertices0,4,...,32 and recomputes its8 normalized facets. Both use radius7071/25000. All vertex squared norms equal49999041/625000000<2/25. Independent exact BigInt arithmetic checked every normalization identity, positive scale, squared norm and source-facet match. The finite Lean proofs use interval_cases/norm_num, with only a symbolic positive-multiplication step after normalization.

The original rational provenance file is immutable evidence of the unchanged numbers. Diagnostic and status JSON files identify current source and kernel-check boundaries.
