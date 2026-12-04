# Checkpoint 07 — disjoint third factor batch and bounded diagnostics

2026-12-04T20:37Z. The exact H1 remains IN_PROGRESS with two sorry placeholders in the integrated candidate. Eight exclusions are kernel verified; the full 7841 helper remains unverified after two runner shutdowns.

## Expanded factor search
The independently reviewed factoring-v3 packet preserves all numerical input checks, verified-factor parsing, residue handling, source pins and build controls from v2. It assigns each of the four exact 7321/9497 cofactors eight disjoint lanes of eight curves. Lane i uses sigma4000000+100*i through4000007+100*i. Settings remain B1=1000000 and B2=100000000, with300seconds per curve,128MB stage2, and1800seconds total script budget including build. Separate workflows for each q permit cancelling that q's work after finding a useful factor while retaining the other q's search.

These are at most256 additional curves, with four concurrent jobs per q. Explicit completed/attempted/remaining sigma lists and raw residues distinguish bounded failures and interruptions from completed no-factor computations. Numerical factor discovery alone never certifies the Lean target. The existing v2 jobs remain disjoint and active when this packet is prepared.

## Arithmetic representation benchmark
A bounded comparison on q7321-L at sigma3000000, B1=10000/B2=1000000 tested GMP-ECM's documented forced base2 representation against automatic mpz_mod. Both returned no factor. Automatic took4.206seconds wall (1.331seconds stage1 CPU); forced base2 took5.126seconds wall (1.766seconds stage1 CPU). This small performance experiment supports retaining automatic arithmetic, without claiming a general speed theorem. Exact commands, input and executable hashes and raw outputs are preserved.

## Local storage recovery
Only three reproducible native-link archives in this worker's own Lean installation were removed to recover372568462bytes: libLean.a,libStd.a,libInit.a. Compiler/shared libraries and all olean/private/IR files were preserved. The two direct numerical witnesses and both hx eliminations compiled again with exit0 and empty axiom lists. The cleanup receipt records hashes and restoration source. Official final validation continues to require a fresh complete hosted toolchain.

## 7841 next check
The independent source audit identified repeated kernel trial-division primality checks as an avoidable cost. Separate diagnostic candidates preserve all original theorem hypotheses and conclusions while testing certified norm_num primality proofs and an equivalent bounded divisor predicate. The immutable full source remains unchanged. Instrumentation and dependency-safe slices will expose real Lean diagnostics and retain each completed slice before a later heavy step. No optimization candidate is claimed verified by this checkpoint.

