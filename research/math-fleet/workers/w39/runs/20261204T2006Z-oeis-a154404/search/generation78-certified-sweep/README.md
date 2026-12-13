# Independent exact positivity certificate sweep

Generation 78. New consecutive interval [50014449377281, 50014516486144], 67,108,864 integers. Each has an explicitly emitted registered witness and each witness independently passed a complete primality check. This follows the immediately preceding 8,388,608-target packed-count/positivity checkpoint; total fresh coverage this generation is 75,497,472. The new frontier is 50014516486145.

The new verifier deliberately differs from the search: the search derives Catalan values by binomial formula, uses a plain byte segment over every integer, and searches the small shifts then falls back to complete trial division. The verifier derives Catalan values by recurrence, generates base primes by a linear least-prime sieve, sieves only odd numbers in an independently constructed bit segment, and independently trial-divides every witness outside that segment. It reads each full indexed tuple, verifies consecutive ordering, no missing/extra lines, exact n=F_s+C_t+p with s>=2,t>=1, odd p>=3, and p prime. Both rely on elementary Eratosthenes/trial division, not Miller-Rabin, probable primes, unverified external tables, or Lean native decision axioms. The verifier independently checked all 8,388,608 earlier g78 witnesses as well. This does not turn the earlier packed census into a double exact-count census.

Reproduce from this folder (copy witness.cpp from ../generation78-witness-census/):
```sh
g++ -O3 -std=c++20 -Wall -Wextra witness.cpp -o witness
g++ -O3 -std=c++20 -Wall -Wextra certify_witness.cpp -o certify_witness
for j in 0 1 2 3 4 5 6 7; do
  mkdir -p q$j
  (cd q$j; lo=$((50014449377281+j*8388608)); ../witness "$lo" 8388608 >witness.log && ../certify_witness "$lo" 8388608 witness.tsv >certify.log)
done
wc -l -c q{0,1,2,3,4,5,6,7}/witness.tsv
sha256sum q{0,1,2,3,4,5,6,7}/witness.tsv
cat q{0,1,2,3,4,5,6,7}/witness.tsv | sha256sum
```
All eight searches and all eight independent checks completed with exit zero. The full 2,299,007,327-byte witness stream is not committed; per-shard hashes and complete concatenated digest are recorded. The finite positivity evidence is not a universal proof, no upstream filing.
