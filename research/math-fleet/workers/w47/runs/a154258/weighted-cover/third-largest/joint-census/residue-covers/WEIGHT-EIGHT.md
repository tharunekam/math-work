# Every covering conductor has weight at least nine

For weight at most eight there are 37 divisibility-maximal normalized conductors. The largest is 4,374. Applying the exact method in CONDUCTOR-WILDCARDS.md to their joint cofactor gives a 34,143-bit common modulus for the sample-separation test. Both parity samples contain 2,048 Fibonacci index pairs with pairwise unit differences modulo that modulus. The largest possible number of unknown prime divisors allowed in any sector is 441.

All 74 combinations of a maximal conductor and a parity were excluded. The complete searches use 876 nodes in total, with maximum depth four. The heaviest even case uses 186 nodes at M=1080, and the heaviest odd case uses 139 nodes at the same M. Every claimed exclusion permits an arbitrary target per explicit odd prime and an arbitrary covered sample position per possible unclassified prime. The 74 negative results therefore apply to actual covers. This bounds the conductor weight without imposing a limit on the number of covering primes.

The following commands recheck the exact cofactor arithmetic and every pairwise separation at the archived inputs, then rebuild the weighted searches.

```sh
unzip weight8-receipts.zip -d /tmp/a154258-weight8-archived
python conductor-wildcards.py --rank 8 --existing-points /tmp/a154258-weight8-archived --output /tmp/a154258-weight8
python check-wildcards.py /tmp/a154258-weight8
```

To generate the same inputs from scratch, omit the existing-points option. The archive includes the two sample lists, all 37 G remainders and quota bounds, all explicit odd-prime sets, the 74 complete verdicts, and the two original checker logs.
