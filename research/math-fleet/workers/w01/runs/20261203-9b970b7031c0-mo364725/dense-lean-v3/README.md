# Kernel-checked triple-density extension

`W01MO364725.DenseThree.three_dense_extension` proves the exact MO364725 extension conclusion for every positive dimension under the bound that at most 3(m−n)−1 n-element faces are missing. It requires no complete-lower-skeleton hypothesis. The signed integer-chain definition of acyclicity and all other original assumptions are unchanged.

The strict thirteen-module build exited zero at 2026-12-03T18:17:03.808559Z. The final theorem uses only propext, Classical.choice and Quot.sound. Exact DenseThree.lean SHA-256: ab3f55aa6ce74d547a4380c68ecdaece0c3b631be93445fd36c50b2bc562bccb. `manifest.json` and `combined-receipt.json` record the immutable module hashes and observed kernel result. `../dense-lean-review/three-final-review.json` records the source/receipt audit and the reviewer's disclosed authorship of several prerequisites. The historical proof note predates the final build and ends with the earlier2u verification status; the final receipt establishes3u−1.

The proof takes a maximal admissible extension. Three missing lower faces would violate the bound, so elementary expansions complete the lower skeleton. Integral acyclicity forces an odd coface if a ridge remains absent. Counting its one-vertex and two-vertex outside layers, plus exclusion of a complete missing star, forces at least3(m−n) missing ridges and contradicts the assumed bound.

This is a complete local Lean proof of the stated special case. It is not the unrestricted original conjecture, a new hosted-checker verdict, or a canonical upstream merge. Official R1 and merged math-work intake PR44 remain separate and unchanged; the existing coordinated publisher owns that pending publication.
