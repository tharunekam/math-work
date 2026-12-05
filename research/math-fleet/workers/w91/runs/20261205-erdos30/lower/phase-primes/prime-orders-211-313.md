# Fifth-site bounds at prime orders 211 through 313

The candidate theorem covers the 19 primes from 211 through 313. For each of them, an explicitly certified scalar recurrence produces at least p integer Sidon marks in [1,(p−1)²−5]. These lengths lie past the end of the previously kernel-verified contiguous range at 39,595. The primes from 7 through 199 already follow from that range.

The source checks the primitive order p²−1 using binary powering with intermediate products. One check for each distinct prime divisor rules out all smaller orders. For the empty window, each block checks its own successive recurrence states and the endpoint shared with the next block. The range theorem enumerates all primes between its endpoints and applies the individual witnesses.

Independent arithmetic checked 100 order tests and 10,015 sites for these 19 primes. The focused Lean job checks the source, original supporting lemmas and axiom closures at the same pins as the earlier finite-Sidon results. Its kernel result is pending.
