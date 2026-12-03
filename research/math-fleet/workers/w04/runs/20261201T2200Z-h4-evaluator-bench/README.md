# Scoped Green14 H4 evaluator benchmarks

These four source/guard pairs prove one literal leaf of the existing H4 evaluator. The independent bounded replay uses 1,427 actions: 299 splits, 828 forced steps, and 300 conflicts; maximum relative depth is20. The variants compare the original kernel evaluator, proof-producing call-by-value evaluation, a literal state snapshot with proved equality, and an optimized action evaluator with a separate soundness proof.

Every guard states the original `Closed benchmarkState` proposition. Sources are43–49KiB each, below the existing helper limit. The unchanged helper adapter's source-policy/schema/assembly checks and independent mathematical source review passed. No Lean run has yet been observed for these bytes.

This is a scoped performance/compatibility experiment. It does not prove full H4, resolve the parent Green14 question, or count as a registered obligation solved. The previous full H4 check failed after a long run with no recovered Lean verdict. Fixed-depth splitting left highly uneven leaf computations; size-capped splitting is being investigated separately.

The existing helper workflow, compiler pins, timeout limits and allowed-axiom checks remain unchanged. Do not introduce a permissive cbv step limit that the final official proof lint would reject.
