# Preserving the exact cutoff while avoiding low-bit search work

Status: a proposed implementation optimization, not applied to frozen v9. Parent authorization is to finish the controlled 100,000-node v9 prefix first, then validate exact U/V and certificate equality on substantial saved states before using an optimized continuation.

The five-second real-search cProfile batch from 35,866 to 36,095 entered nodes records 7,401 sharp tests, approximately 32 per entered node. Cutoff computation takes about 90% of profiled time, and candidate-range generation about 34% of total time. The source, raw profile, text report, and receipt are frozen in `generator/v9_profile_35866.*`. Instrumentation overhead means its elapsed time is not an estimate of ordinary throughput.

## Stop when both bounds have the same encoded value

Let Q(u) be the existing upward quantization of `u-N` to at most eight significant binary bits, followed by adding N. It is the least permitted grid value at least u, and is monotone. The overflow normalization in the existing implementation gives the same grid value when a rounded mantissa crosses a power of two.

At any stage of the existing integer binary search, its eventual exact endpoint belongs to the current closed interval [lo,hi]. This remains true irrespective of whether the tested predicate is mathematically monotone: each branch of the program replaces the interval by one of its subintervals.

If Q(lo)=Q(hi), monotonicity of Q shows that every integer in [lo,hi] has the same encoded value. The rest of the original binary search therefore cannot change the final quantized cutoff. An optimized implementation may stop at that point and return this common encoded value, followed by the same exact final guard and V=16U.

This argument preserves the actual deterministic output of the existing implementation. It does not replace or remove any mathematical guard. It is also applicable when the finite-window estimate has discrete jumps, so it avoids adding an unproved monotonicity assumption about that estimate.

## Required validation before continuation

Use a separately versioned implementation, preserving frozen v9 and every checkpoint source hash. On at least a thousand source-bound saved states, including large cutoffs and both leaf and branching states, compare the original and optimized U/V values exactly. Recompute the candidate children from each equal cutoff and compare their lists. Record source hashes, input-state digest, every mismatch, and sharp-test counts. A source/configuration migration must be explicit and retain the previous checkpoint; silently monkey-patching the frozen driver would invalidate its provenance.

The planned change should reduce arithmetic work and leave the certificate shape unchanged. It does not establish a new mathematical theorem, solve the exponent-seven target, or justify a search result that has not passed Lean.
