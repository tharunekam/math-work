# The terminal capacity through 4,698 bits

For a unitary perfect integer whose unique repeated odd prime is 53, let e be its 53-adic valuation and P its largest odd prime divisor. The terminal capacity argument yields **P > 2^4698 whenever e ≥ 16,777,216**. This uses no congruence assumption on the binary valuation. It applies to the high-level branch of the signed reduction.

The proof uses the same finite cancellation over ordinary primes and vanishing binary supply as [the earlier 3,357-bit result](HIGH-LEVEL-BOUND.md). At most one unitary component supplies any given simple odd prime. With P≤2^B the terminal 2^u·53^v−1 contributes at most floor(log₅₃(2^B))−floor(log₅₃(2^u)). Every summand is nonnegative.

Through 4,096 bits we exhausted the admissible exponent pairs by proper small-divisor tests and the necessary base-two Fermat test. The 220,614 eligible Fermat inputs retain 2,478 candidates with total ordinary capacity 1,242,190. The 1,283 retained pairs at heights up to 2,048 reproduce the earlier independently verified list. The highest possible exponent of 53 is 715. Since 2·53^715>2^4096, the final column is empty. The ordered integer coordinates and normalized summary have SHA-256 c3cb84aecabe3f7401cb430f7d451097a6b4adfd9256f17c50c286c33fc80188.

From that range through B=4698, an independent divisor sieve retains every additional admissible pair with no prime divisor at most 1,000,000. In this outer range all such trial divisors are proper. Two implementations using opposite residue-table orientations give 37,512 total pairs and capacity 16,759,795 at B=4698. This lies 17,421 below 2²⁴, proving the strict bound. The first implementation independently scanned each larger integer height through 5120 and found 4698 to be the last height below 2²⁴ with this specific hybrid test.

The local GMP enumeration and both outer sieves completed. A hosted OpenSSL check reconstructs every integer coordinate and compares its digest with the GMP result. It also repeats both outer sieves. Its result should be taken from the authenticated run artifact. These finite integer computations have no Lean certificate of the 4,698-bit endpoint.
