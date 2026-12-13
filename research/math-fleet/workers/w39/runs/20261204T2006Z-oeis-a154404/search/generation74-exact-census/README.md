# W39 generation 74 exact contiguous census

New interval [50014348713985, 50014357102592], 8388608 consecutive integers immediately following the g73 endpoint. No gap and no repeat. Both original independently implemented sieves from generation64-packed-count were fetched from the actual current branch; local source blobs and SHA-256 were identical before compilation. Packed execution merged odd-residual intervals and counted bit planes. Direct execution independently enumerated indexed shifts via binomial Catalans and Fibonacci recurrence, sieved each odd residual interval, and accumulated counts in ordinary integer arrays, in four shards.

Both complete output streams contain 8388608 lines and 176168870 bytes, with byte equality established by cmp and common SHA-256 8c29c382e68b6bfc1259a93c413d79ac23284f19c61f00234caa198012749fb1. Every target has >=8 distinct odd-prime summands and >=8 indexed triples. The unique minimum of both is 50014350867403, with precisely 8 registered triples. A separately coded Python exact audit regenerated all 1715 eligible indexed pairs, classified 1706 distinct residuals, and used 7159875 trial divisions by a complete base-prime list to confirm the 8 witnesses in audit.log. No zero. No new Lean verification.

The previous contiguous endpoint was 50014348713984. The cumulative finite extension over the published limit 50000000000000 is now 14357102592. This is not universal.

Reproduce from the pinned g64 sources and commands in RECEIPT.json (timings from /usr/bin/time, format '%e %U %S %M'). The exact source and result hashes, shard logs, independent audit and timings are preserved. The large TSV streams are represented by reproducible hashes, not uploaded. Preserve original source authorship.
