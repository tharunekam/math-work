# B500 obstruction for a prime of restricted Fibonacci rank

Fix any Q>2200 with Fibonacci rank z(Q) dividing 5040. Even allowing one arbitrary residue for every odd prime at most 500 and one arbitrary residue for Q, the combined classes cannot hit every admissible Fibonacci shift, on either input parity.

The 30-prime core in b500-g5040.json comes with a prime-group lift certificate. For each removed prime, its recorded three-position bad-event count bounds the single-position event, since the first position belongs to the triple. Thus any core-safe starting pair can be restored to all base primes. The period lcm of the core is 241920. The Fibonacci matrix at index 5040 is scalar modulo Q because Q divides F_5040. Its determinant is one because the index is even. The scalar therefore has square one, making 10080 a full pair period. Every index step in the ordinary core lifting is divisible by 241920, hence it preserves the Q-safe first position as well.

For rank at most 503, every possible Q is in candidates.json. The factor and period arithmetic is replayable with verify_candidates.py. On 16,384 fixed admissible pairs, the largest occupancy over all 28 primes is 129 on even inputs and 114 on odd inputs. The weighted search permits that many arbitrary surviving rows for Q and still returns cover=0 on both parities.

For rank at least 504, fix t and take candidate indices s of one parity in a width-504 interval. The largest difference is 502. If Q hits three shifts in this block, their Fibonacci terms have a common residue x. For an index n of the fixed parity, Cassini's identity gives y²−xy−x²=(−1)^n with y=F_(n+1). This quadratic over the prime field has at most two roots. Two of the three Fibonacci states coincide, so the invertible Fibonacci transition returns to its initial state over their positive difference. In particular F_difference=0 modulo Q, contradicting the minimum rank 504. Filtering for shift admissibility and desired input parity preserves the argument. The weighted verifier grants Q any two surviving positions *in each block*, in each case adding the two largest live row weights to the capacity. A search with 256 blocks closed on both parities.

From the repository directory containing weighted-core.cpp and second-largest/, call

```sh
python3 second-largest/triples/rank-block/verify_candidates.py
python3 second-largest/triples/rank-block/conditional.py second-largest/triples/rank-block/candidates.json /tmp/b500-g5040.json
cmp /tmp/b500-g5040.json second-largest/triples/rank-block/b500-g5040.json
```

This file and receipt concern ranks dividing 5040. An unconditional B500 result additionally needs constraints on the rank of every putative largest prime factor.
