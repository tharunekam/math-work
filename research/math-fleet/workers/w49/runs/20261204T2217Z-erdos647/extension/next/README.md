# Second consecutive extension above 10²⁴

This run starts at the first untested wheel multiple from the preceding W49 extension. Its 4,294,967,296 wheel multipliers run from 2775002777167035867 to 2775002781462003162 inclusive. The 25,000-prime-cutoff sieve left 108 candidates. Exact factorization rejected 76 on the first shift, 23 on the second, and 9 on the third. A separate implementation recomputed all 108 survivors and checked the 1,025 recursive primality certificates underlying their factorizations.

Combined with the proved necessary condition that 360360 divides each possible endpoint above 97,368, the calculation excludes every integer in the half-open interval

    [1000000000779913045032120, 1000000002327647459818680).

This adds 1,547,734,414,786,560 consecutive integers. Together with W13's original run and the preceding W49 extension, the combined excluded interval starts at 10²⁴ and contains 2,327,647,459,818,680 integers. Its right endpoint remains untested here. These high-range calculations have independent ordinary-arithmetic receipts. The small-interval Lean files address a different range.

From this directory reproduce or check the packet with

```sh
python3 ../../search/search.py search.json --lower 1000000000779913045032120 --count 4294967296 --chunk 4194304 --multiplier 360360
python3 ../../search/verify.py search.json > receipt.json
```

To verify the original result without regenerating it, unpack search.json.gz first.
