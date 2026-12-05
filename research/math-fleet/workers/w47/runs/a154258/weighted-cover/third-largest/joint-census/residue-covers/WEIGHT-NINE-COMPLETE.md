# Every normalized joint conductor of a Fibonacci shift cover has weight at least ten

Let T_p be the Pisano period modulo an odd prime p used by a finite congruence cover of the parity-admissible shifts F_s+F_t². Put M=lcm_p(T_p/gcd(T_p,6)) and

    W(M)=v₂(M)+[M is odd]+Σ_(q odd prime) (q−1)v_q(M)/2.

Every such cover satisfies W(M)≥10. The conclusion allows any finite number of covering primes.

## The finite reduction

The 53 divisibility-maximal conductors of weight at most nine suffice. The largest is 13,122. If a normalized prime period divides a maximal conductor m, then T_p divides 6m. Hence p divides both F_(6m) and F_(6m+1)−1. The replayer computes their gcd, removes every prime up to 1,000,000, and removes the additional completely trial-certified factors in trial-hints.json. Every omitted prime divisor of the remaining integer R exceeds 1,000,000. The integer h determined by

    1,000,001^h ≤ R < 1,000,001^(h+1)

bounds the number of omitted primes. The largest h among the 53 sectors is 1,355.

For each conductor and each input parity the archive gives a finite list of parity-admissible indices whose shifts force an odd prime for that input parity. Every distinct pair of shifts has difference coprime to R. It follows that any omitted prime can cover at most one of these positions. We grant h arbitrarily chosen positions, plus one arbitrary residue for every explicitly listed odd prime. All 106 relaxed covering instances are infeasible.

Two common lists contain 2,560 positions each. They are separated modulo the 116,973-bit lcm of all 53 remainders. Nine additional sector-specific lists each contain 4,096 positions and need only be separated modulo that sector's own R. The archive deduplicates list prefixes. Rechecking all eleven lists entails 82,030,080 pairwise coprimality conditions. No unproved primality assumption about R or its factors enters the argument.

The even case m=2,160 illustrates the stronger sample. It has 60 explicit odd primes and allows 181 arbitrarily covered positions. The 4,096-position search closes after 304 nodes with 253 weight-based cuts in the original native run. Both parities and all other conductors are detailed in the archive's manifest.

## Exact search and replay

At any node give each remaining row a positive integer weight. An explicit prime can cover at most the greatest weight of one of its residue classes. Arbitrary exceptions can cover at most the sum of the h largest row weights. If these bounds add up to less than the total weight, the node is impossible. The same bound eliminates a proposed label by replacing its column maximum with that label's weight. Branching exhausts the remaining labels. A supported label dominates a zero-hit label when the latter can be discarded. Each leaf is checked against the wildcard budget with integer arithmetic.

The C++ solver was matched against exhaustive enumeration on 600 independently generated small matrices, including feasible and infeasible instances. Its optional feasible witness reports one residue label per column, which the self-test also checks directly. The final 106 certificates all use the original h above; optional refinements from period divisibility and Pocklington certificates are unnecessary.

The complete input archive is weight9-complete.zip with SHA-256 58138b3cf0c82bed09c7bfa5b1b17a3b05bca8abb3a7187e561a43f10779ba05. Run the following from this directory with Python 3, a C++17 compiler and GMP installed.

```sh
c++ -O3 -std=c++17 verify-unit-pairs.cpp -lgmpxx -lgmp -o /tmp/verify-weight9-units
c++ -O3 -std=c++17 wildcard-cover.cpp -o /tmp/verify-weight9-cover
python wildcard-cover.py /tmp/verify-weight9-cover . --self-test
python verify-weight9.py weight9-complete.zip /tmp/verify-weight9-units /tmp/verify-weight9-cover
```

The independent replay regenerates the 53 conductors, all of their known primes and all 53 original cofactor bounds. It checks all source indices, recomputes their Fibonacci values, verifies the full set of unit differences, rebuilds every residue matrix and reruns each covering test. The verifier also supports dividing these same exact checks into independent numbered shards.
