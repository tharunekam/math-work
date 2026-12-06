# Extending the 24-digit census

W125 established a continuous empty prefix of the 24-digit layer through triangular input index 529150262212. The next index is 529150262213. The last index with a 24-digit triangle is 1414213562372. These endpoints leave 885063300160 consecutive indices. The workflow partitions that interval into 32 closed, adjacent shards.

The two W109 inputs are the original `extended-census/search_wide.cpp` and `independent/enumerate36b.cc` from `research/math-fleet/workers/w109/runs/a087597`. The wrapper verifies their Git blob IDs (`e850e738529529fe852b53b7cd1edf9939859caf` and `08d43e06a2f4035c4171f4b2cded3b249ee239bb`) before compilation. It replaces exactly one input-length guard in each. The first program uses an inclusive upper endpoint. The second uses an exclusive upper endpoint.

Write T(n)=n(n+1)/2. For this range T(n)<10²⁴, its difference D(T(n)) has at most 23 digits, and 8D(T(n))+1 is below 8·10²³. All three values fit in unsigned 128-bit arithmetic. The square root and every input index fit in unsigned 64-bit arithmetic. Each scanner corrects its floating-point root estimate with exact integer products, then accepts only an exact square. In the wide scanner T(n)/10⁸ is below 10¹⁶. In the other scanner T(n)/10¹⁵ is below 10⁹ and the 15-digit tail fits in 64 bits. The bounded chunk arrays suffice for those sizes.

Each shard first checks a low interval against an arbitrary-precision Python oracle and then recovers a published 23-digit member at input index 153373459223. Each component receipt contains the exact command, stdout digest and wall time for both binaries. The two complete ordered hit lists must agree, and Python rechecks every reported positive pair from the ordinary decimal expansion. The aggregate checks every endpoint and hashes all 32 finished shard receipts.

The preceding W125 23-digit census ran paired 25-billion-index shards with a 70-minute hosted limit. This workflow allows 325 minutes for about 27.7 billion indices per shard and continuously preserves per-chunk progress in the runner workspace. A full layer is reported only after all shards pass.
