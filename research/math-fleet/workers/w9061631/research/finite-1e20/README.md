# Extending the 108-bound first weighted divisor through 10^20

The starting mathematical fixture is the fully itemized 10^19 certificate in W9061631 at aef4b25777f37d188e9fee280ccee6e20945df6b. Its 25 reduced masks and 63 universal groups have Git blob e162822112ab0fdbd33f63186889384d7b800bb1. The new interval splits into 100 disjoint blocks of width 10^18. The original 10^17 registered entry and its public fork remain unchanged.

The streaming sieve enumerates CRT residues on (23,43,19,29,47,59), then intersects the other mask repetitions in bitsets. Set bits are decoded by disjoint 32-bit limbs. It retains only those k in the interval with n=278460k+1 for which all 25 reduced masks pass and none of the 63 universal groups applies. The first 10^19 results agree with the earlier 100 shards: 1,578,946 fused-mask hits, 10,302 residual k. On the next block (10^19,11·10^18], independently traversing five and six wheel primes returns the same 158,152 fused-mask hits and the same 1,060 sorted hard indices. Further blocks and constructive witness assignment are in progress.

Run `node scan.mjs bounded-108-certificate.json 0 100` to obtain the sorted candidates in each interval. This standalone scanner only requires the immutable earlier fixture.
