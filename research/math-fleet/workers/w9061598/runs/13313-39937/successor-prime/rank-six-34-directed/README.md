# Directed cutoffs at the candidate prime

The previous search enumerates possible least additional simple primes q following each 34-entry boundary. Its original cutoff is a power of two less one. For any candidate q itself, the wide reciprocal bound gives an upper estimate for the entire residual contribution if every remaining simple prime is at least q. If the estimate falls strictly below the row's certified shortfall, q and every larger value are excluded at once.

Binary search probes named candidates in increasing order. Each returned cutoff comes with an actual directed comparison, whose upper integer is strictly less than the lower integer. The correctness of that comparison does not require monotonicity of the calculated numerical upper estimates. On rows with a possible r-dependent simple prime, fourteen additional bisections between 2^56 and the last certified cutoff provide a tighter explicit upper endpoint. The condition q=j·r−1 below this cutoff gives a closed endpoint k for r=39936k+13313.

The low model, rounding and exact row ordering match the preceding finite shortfall computation. An empty list of numeric candidates together with empty multiplier intervals rules out that entire boundary row. Run `node replay.cjs --complete` to recalculate every directed comparison.
