# Complete exact census of the next 2^20 consecutive integers

Generation 63: interval [50014263779329,50014264827904], immediately after the generation 62 consecutive endpoint 50014263779328. Every n has at least fifteen distinct odd prime summands, with exactly fifteen indexed representations at the two and only two minimum-count targets. This is finite verification, not a universal proof.

The merged-interval method sieves the union of every eligible residual interval [max(3,LO-z),HI-z], where z=F_s+C_t, s>=2,t>=1. All eligible shifts are included, and their indexed multiplicity is retained. The exact odd-prime flags in each merged interval are translated back into each target's distinct-prime and indexed counts. Merging overlaps reduces the number of odd residual cells sieved from 894435328 to 286970838; unlike early-stop lower-bound scans this produces the complete count for every n.

The second program constructs Catalans using binomial coefficients rather than the recurrence, independently groups the indexed pairs by sorting rather than a map, uses a linear smallest-prime-factor sieve rather than Eratosthenes for the base primes, and directly sieves each odd residual interval instead of merging. Both sieve by every prime <=sqrt(residual upper bound), so primality is exact with no MR theorem or probabilistic classification. Each output row is n, distinct prime count, indexed triple count. They are byte-identical (22,021,089 bytes). The two implementations share the elementary segmented-sieve principle, not the same code. A third independent Python audit using fast-doubling Fibonacci, math.comb and exact trial division verifies all 1715 eligible indexed pairs at each minimizer, including full lists of prime witnesses. No Lean checker has been run on this finite result.

Run:

    g++ -O3 -Wall -Wextra -std=c++17 merged.cpp -o merged
    g++ -O3 -Wall -Wextra -std=c++17 direct.cpp -o direct
    ./merged > merged.log
    ./direct > direct.log
    cmp merged.tsv direct.tsv
    python3 minimizer.py > minimizer.log
    sha256sum merged.tsv direct.tsv

Both full streams are reproducible, not committed. Checksums and exact logs are in the receipt. The cumulative interval beyond the published 50 trillion frontier contains 14,264,827,904 consecutive verified targets, with the fifteen-summand guarantee specific to this new interval. The full conjecture remains open.
