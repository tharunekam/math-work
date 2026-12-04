# Kernel-checked finite-bin lemmas

The pinned verifier accepted each module below. Every reported theorem lists only Lean's standard axioms propext, Classical.choice and Quot.sound. The per-module receipt binds the Lean source, compiled object, verifier log and imported local helper receipts.

| Module | Checked conclusions |
|---|---|
|FiniteBinOccupancy|The integer pair-priced score is maximized at the ceiling of the coverage coefficient divided by the positive pair price. Summing this optimum gives the scaled price bound for arbitrary occupancies with at most K unordered pairs. The squared excess-coverage inequality gives (coverage−first moment)²≤2K·second moment with natural subtraction.|
|BinaryHammingVolume|A finite coordinate set's subsets of cardinality at most k number exactly the sum of binomial coefficients through k. The volume obeys Pascal's recursion and the integer attenuation dʳV(w,k−r)≤V(w,k) under the checked ratio condition.|
|EndpointBinMoments|A sliding window across nested residual families has cardinality at most the larger endpoint count. R sub-bins per block contribute at most 2R times the sum of endpoint powers for any natural moment. Strict price and squared-moment gates rule out a fully covered finite window.|

The substantive statements and their hypotheses appear in the Lean sources. Reproduce a module by running `python check_bins.py NAME` in this directory against the shared pinned runtime. None of these receipts on its own certifies the catalog root.
