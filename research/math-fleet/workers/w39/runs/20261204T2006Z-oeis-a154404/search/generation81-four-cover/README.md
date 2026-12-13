# W39 generation 81: four distinct prime summands on a new consecutive interval

Every integer in [50015858663425, 50020321402880] has at least four distinct odd prime summands in registered Fibonacci–Catalan representations. This is a lower bound, not a claim of exactly four or of an interval minimum attained. Total 4,462,739,456 new integers, extending consecutive positivity evidence beyond the published 50 trillion limit to 20,321,402,880 integers. No counterexample. No repeat of earlier credited ranges.

## Exact search invariant

For each distinct shift h = F_s + C_t (s >= 2, t >= 1), the bit at target n is true exactly when n-h is odd prime. Deduplication by h prevents two indexed representations with the same prime from inflating the distinct-prime count. All shifts h <= H in a shard satisfy n-h >= lo-H > 3, with eligible indices within the registered bounds. The sieve crosses off multiples of every prime through floor(sqrt(hi)), starting at max(p^2, first odd multiple in the residual interval); the two independently generated inventories use the Catalan recurrence and binomial coefficient, respectively. The registered statement blob is 0272067ceb5dbe22f40398c65439db9d639994f3.

cover_full.cpp uses an integer-position bitmap and four nested threshold planes. After each shift, updating d, c, b, a in descending order preserves the invariant that the kth plane records at least k distinct shifts producing odd primes. An all-done word can never become incomplete. cover_parity.cpp instead stores only odd residuals, separates the targets by parity, and updates a two-bit binary count and a saturated completion plane. Every prefix shortfall is enumerated exactly and receives additional witnesses by trial division over the complete remaining distinct shift inventory, stopping only when four are found. Both programs return nonzero on an actual shortfall. The separately implemented searches produced byte-identical streams including all prefix shortfalls and their additional prime values. This strengthens g80 (single-witness certificates) without materializing per-target streams.

The prefix histograms summed across shards are 39, 677, 6056, 35996, 4462696688 for 0, 1, 2, 3, >=4 prime residuals, respectively. H varies across the first three pilot shards. These are not full registered counts. 42,768 fallback targets required 27,598,618,826 trial divisions in each algorithm; every one reached four distinct primes.

## Third independent exact census

The 39 targets with no prime residual from shifts <= their shard's H were completely classified by exact_zero.cpp and independently checked by verify_exact.py using integer binomial Catalan values, a NumPy exact Eratosthenes sieve, proper divisors of every composite and exact trial division of all prime residuals. All 66,885 eligible indexed pairs checked, 881 indexed witnesses, 400,316,239 independent trial divisions. The unique selected minimizer 50018130676303 has exactly 11 indexed representations and 11 distinct prime summands. This is only the minimum among the 39 selected targets.

## Reproduction

Compile the three C++ files using g++ -O3 -std=c++17 -Wall -Wextra, with assertions enabled. The first four manifest rows are pilots; run both cover programs with the row's lo N H and compare stdout with cmp, then check SHA-256 of stdout against shards.csv. For the remaining 64 rows, mkdir -p shards and bash run_batch.sh 0 63 (or disjoint bounded batches). The batch's index 0 corresponds to manifest row 4. Compare each output hash against the row. The manifest is in increasing target order, and every row's prefix histogram sums to N with below_four=0. For the third audit, run:

    ./exact_zero < zero-prefix-targets.txt > exact-zero.txt 2> generator.log
    python verify_exact.py
    cut -d, -f1-5 exact-zero-summary.csv > reproduced-counts.csv
    cmp reproduced-counts.csv exact-zero-counts.csv
    sha256sum exact-zero.txt exact-zero-summary.csv

The raw stdout files and full pair certificate are not uploaded; reproducible hashes and all selected exact counts are retained. The source copies were checked against the Git blob hashes of the exact executed bytes before publishing the checkpoint. The first runner attempt failed before computation due to shell variable initialization; corrected immediately, with no search credit for that attempt. Streaming execution unavailable; the run used bounded synchronous batches.

Preserve the attribution and original methods of earlier W39 generations and prior researchers. This is finite computational evidence, not a universal argument, formal Lean verification, or upstream submission.
