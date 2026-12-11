# Contiguous extension with thirteen distinct odd prime summands

New interval [50014260633601,50014261682176], immediately after generation 59's endpoint 50014260633600. Both complete implementations certify at least thirteen distinct odd prime summands per target, not the exact minimum. This is a finite computational result, not the universal theorem.

The two implementations enumerate precisely Fibonacci indices s>=2 and Catalan indices t>=1 (positive distinct Fibonacci values; retaining one representative of F_1=F_2 is sufficient for positivity). Each candidate shift F_s+C_t is deduplicated. Distinct shifts at a fixed target give distinct odd prime summands and hence distinct registered triples. Primary uses iterative recurrences, byte sieve, and uint16 additive coverage; independent uses fast doubling, binomial Catalan arithmetic, linear base prime sieve, packed odd sieve, and bitwise threshold layers. Sieve bounds cover every sieved residual; primes through floor(sqrt(HI)) are enumerated. All fallback witnesses from both programs are checked by the independent bounded deterministic seven-prime-base Miller–Rabin test (2,3,5,7,11,13,17; strict bound 341550071728321, above every residual). Primary stream is also checked for unique targets, ordered distinct shifts, and valid eligible odd residuals.

Reproduce with:
    python3 primary.py > primary.log
    g++ -O3 -std=c++17 -Wall -Wextra -pthread independent.cpp -o independent
    ./independent > independent.log

Both completed with exit 0. Primary 11.43 seconds; independent 1.98 seconds. Primary 29271 fallback targets, independent 24876; audit 703911 prime occurrences, 239914 distinct residuals. No target below thirteen. Raw fallback streams are reproducible rather than committed; hashes are in RECEIPT.json. The earlier exploratory four-million-size primary run exceeded a 60-second envelope and was discarded; only the fresh one-million-size complete runs are evidence. Code is adapted from generation 59 (prior blobs in receipt), preserving its generation 45 attribution.

The consecutive checked extension beyond 50000000000000 is now 14261682176, using the existing preceding packets. The thirteen-summand bound applies only to this new interval, not the entire previous extension. No Lean check, universal proof, or counterexample is claimed.
