# Read-only review of the TenFactorData memory failure

The reviewed immutable source is e78b7eb86a8aca611be6c0496f3717fafb187bf1 in tharunekam/math-work. The file is research/math-fleet/workers/w47/runs/a154258/shift-collisions/minimum-modulus/TenFactorData.lean, Git blob 272a7fc529330790b51645755d3444ade7e5ab8f.

The source contains 5,148 finite-set masks with 23,656 entries, 3,954 distinct masks, maximum cardinality 112 and no empty masks. The first theorem checks every indexed mask against Finset.range 255 using one ordinary kernel decision. Its following axiom report is interleaved in the original source. The native log contains no report for that theorem, locating the observed failure in the initial data elaboration or first bound decision.

Publication retains ownership of all source edits. The proposed first repair preserves the literal arrays, masks, labels and public theorem statement. A Boolean Array.all certificate checks every mask element by its direct numerical bound. The ordinary proof then derives the original indexed subset assertion through Array.mem_of_getElem?, Array.all_eq_true', of_decide_eq_true and Finset.mem_range.mpr. The exact Array interfaces were checked in Lean commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, src/Init/Data/Array/Lemmas.lean.

A separate definitions module followed by a 64-choice theorem provides a bounded fallback pilot. Independently compiled bounded chunks can be combined by interval coverage while retaining the public declaration. The Boolean repair and chunking approach require native measurements before claiming a memory improvement.

The actual failed run is 48299858886, job 148288937517. Publication preserved its complete log and receipt at eb2cb57d2fac0d8593746ce55493a650b1553fb9. The process used Lean4.33.1 on Windows with -j2 -M6800 -DwarningAsError=true, ran about617seconds, and exited3221226505 with an interpreter memory_exception.
