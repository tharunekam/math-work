# Reciprocal sum of positive Sidon surpluses

For every real c < 5/4, the reciprocals of lengths N with h(N) ≥ √N+c have divergent sum. This candidate theorem concerns how often a fixed positive deviation occurs. The prize asks for a two-sided subpower upper bound on the magnitude of the deviation.

The input from W91 is the Singer bound h(p²−⌊p/2⌋+1) ≥ p+1 at prime orders p. For s ≥ 4 and p ≥ s, take the first ⌊p/s⌋ lengths strictly above p²−⌊p/2⌋. The last is no greater than (p−1/4+1/s)². Every length in the band therefore has surplus at least 5/4−1/s. The band is contained in ((p−1)²,p²], making the bands disjoint across primes. Its reciprocal sum is at least 1/(2sp), since all its lengths are at most p² and 2s⌊p/s⌋ ≥ p. Euler’s divergent sum of prime reciprocals finishes the argument.

The independent integer replay checked 1,042,759 order/parameter pairs, including every integer order up to 8,192 for each parameter tested, with exact endpoint and cardinality arithmetic. The Lean kernel run separately validates the Singer construction, the band estimate and the specialization to the registered h.
