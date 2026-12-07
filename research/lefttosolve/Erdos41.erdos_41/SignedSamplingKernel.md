# Boolean signs sampled without replacement

Let x₁,…,x_K be ±1 and let P=Σxⱼ≥0. If 4rK≤P², sampling exactly r different positions without replacement gives

    r! Σ_{|J|=r} ∏_{j∈J}xⱼ ≥ (P/2)^r.

For P≥εK the mean r-fold product over the distinct coordinate subsets is therefore ≥(ε/2)^r for 4r≤ε²K. Repeated equal signs still refer to different positions. The zero-length sample contributes one. Global sign reversal gives the corresponding statement after centering the direction of the bias. This is a signed-product inequality, so a tail bound on the number of individual positive signs alone would lose the required cancellation.

Write S_r for the ordered distinct-coordinate sum. The recurrence S_{r+2}=P S_{r+1}−(r+1)(K−r)S_r follows by appending another sign to a product and separating repeated positions, using xⱼ²=1. In the indicated range, induction gives 2S_{j+1}≥P S_j≥0. Iterating and identifying ordered sums with r! times the enumerated unordered sum proves the claim. The arguments appear in `SignedSamplingRecurrence.lean`, `SignedSamplingPositivity.lean`, and `SignedSamplingSubsets.lean`. The last module's `positive_empirical_sum` is the result with the actual recursively enumerated subsets. `receipts/signed-sampling-without-replacement-kernel.json` records warning-fatal pinned Linux Lean 4.33.1 compilation and full axiom output for all three modules. The signed real-coordinate result allowing intermediate values, with 8r≤ε²K, is in `HighOrderIndividualPrimeSieve.md`.
