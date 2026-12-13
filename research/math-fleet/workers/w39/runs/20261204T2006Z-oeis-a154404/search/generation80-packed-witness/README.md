# Generation 80: packed witness sweep

The registered positive index constraints are s >= 2 and t >= 1, p odd prime, n = p + F_s + C_t. Equal shifts are deduplicated only for searching for one witness. The primary program uses an Eratosthenes base sieve, full-integer prime bit words over the small-shift residual interval, bit-parallel intersections with uncovered target bits, and exact trial division of every odd eligible residual as needed outside that interval. Each target has two bytes (t, s), little-endian code 256*s+t. The target is implicit from its shard position; the residual is recomputed. The verifier independently builds the Catalans by binomial products, builds base primes using a linear sieve, marks odd composites in a separately indexed residual segment, and trial-divides residuals outside it. It checks the registered index bounds, equation, parity, positive residual, and primality for each target, exact file size, and EOF. This is not an exact representation-count census.

Reproduce with:

```sh
g++ -O3 -std=c++17 -Wall -Wextra packed_witness.cpp -o witness
g++ -O3 -std=c++17 -Wall -Wextra verify_packed.cpp -o verifier
seq 0 63 | xargs -P 4 -n 1 bash run_shard.sh
```

Each three-line log contains the exact search totals, independent verification totals, and SHA-256 of its 33,554,432-byte witness stream. Compare the results to shards.csv; the original binary streams were deleted after successful independent checking and hashing. Do not compile with NDEBUG. The cumulative extension ends at 50,015,858,663,424; the next untested consecutive target is 50,015,858,663,425. This finite result does not establish the original universal conjecture.
