# W39 generation 82: six distinct odd-prime residuals

This extends generation 81 at its next untested integer, not its already checked range. The registered statement has blob 0272067ceb5dbe22f40398c65439db9d639994f3. We use s >= 2, t >= 1, odd prime p >= 3. For fixed n, each distinct shift h = F_s + C_t <= n-3 gives a distinct possible prime p=n-h. A prime at such a shift gives at least one indexed representation. Conversely, a complete indexed census must retain coincident shifts and all eligible pairs. For these heights the index bounds s <= n+1 and t <= n are automatic for the enumerated positive indices.

## Exact finite result

All 135,266,304 targets from 50,020,321,402,881 through 50,020,456,669,184 inclusive have at least six distinct prime summands. No counterexample. This is a stricter threshold than generation 81's four and no assertion of the exact minimum throughout the new interval. The cumulative consecutive extension past the published 50,000,000,000,000 endpoint is 20,456,669,184.

The prime bitmap represents the exact residual interval [lo-H,hi], H=2^28, because both programs enumerate all primes through floor(sqrt(hi)) and cross off all their multiples in the interval, starting at p*p. Only odd residuals are counted. Both algorithms count every distinct shift <= H until the threshold is reached. The binary counter masks satisfied lanes and marks the first 6 (binary 110); the independent unary counter stores the six cumulative threshold masks updated in descending order. Every unsatisfied lane is checked over the remaining distinct eligible shifts, using exact trial division. The odd version's base-2 strong compositeness test only rejects a number proved composite by a necessary condition for odd primes; passing the test never establishes primality. The full version directly trial-divides every eligible odd fallback residual. Their complete streams match, with 21,266 fallback targets. All five shard digests and both division counts are recorded in shards.csv. The full version performed 15,399,276,781 trial divisions; the odd version 13,512,170,936. The previous sources and authorship are preserved at b2fb7642bc907fe4dd4bb886a7de7bcee2c086c1.

## Targeted complete census

Among all 18 targets with at most one prefix prime, a third program classified all 30,870 indexed pairs by exact trial division. The independent Python audit reconstructed every pair using binomial Catalan values and checked the factors and prime residuals; the original C++ primality proofs are trial division. It found 429 indexed prime witnesses. The minimum in this selected set is exactly 16 at 50,020,388,630,099, not a minimum over the entire interval.

## Reproduction

Compile cover_odd.cpp as odd and cover_full.cpp as full with g++ -O3 -std=c++17 -Wall -Wextra. For each row of shards.csv execute bash run_shard.sh SHARD LO N H and compare the output digest and summary. Shard 0 was originally a separate pilot with matching complete output; the rest used the runner. Extract survivor targets with before <= 1, compare low-prefix-targets.txt, compile exact.cpp with the same flags as exact, run ./exact < low-prefix-targets.txt > exact-pairs.txt, then python verify_exact.py and compare exact-summary.txt and the receipt hashes. The source blobs were compared to local executed bytes after upload. Unfinished grouped invocation contributed no credited target. Next untested integer: 50,020,456,669,185.

This is a finite exact computation, not the full conjecture or a Lean checker result. No upstream submission is intended.
