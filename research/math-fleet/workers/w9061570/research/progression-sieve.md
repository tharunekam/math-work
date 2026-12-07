# Proper factors for three terminal-prime progressions

For the prefix F with encoding C, put d=F-10 and L=L0+ut. Each progression
has d dividing N=10C*10^L+1. For each prime s<=4,000,000 coprime to 10Cd,
the numerator modulo s is 10C * 10^L0 * (10^u)^t + 1.

Enumerate residues to a full period or the requested upper t bound. Once
a zero occurs, each repetition at its period gives a proper prime divisor
of N/d because s and d are coprime and the quotient exceeds the sieve
limit. Each archived line lists the first factor found or zero for no
conclusion. An independent Python program checks each claimed prime and
computes N modulo ds directly, independently of the C++ recurrence.

| F | L0 | Period | Terms with a verified factor among t=0,...,2000 |
| --- | --- | --- | --- |
| 2401 | 136 | 199 | 1760 |
| 2187 | 666 | 930 | 1582 |
| 83349 | 12460 | 83338 | 1649 |

The original three-prime R2.H1 permits t>=2. Its first admissible t=2
has a new exact proper factor, 5843, of the 179,136-digit candidate.
The previously recorded t=0,1 divisors 17 and 7187 are reproduced. The
third_R2_candidate_composite Lean theorem is staged alongside the
one-prime-power exclusion. Unmarked rows do not imply primality.

The all-prefix GMP search to F<=100,000,000 and L<=20,000 found 4,805
possible prefixes and 131 integral ordered terminal candidates, all
reported composite by GMP. Its receipt is prefix-100m-20000.txt. The
earlier 25,000,000-prefix run additionally has independently replayed
proper-divisor or Fermat witnesses.

    g++ -O3 -std=c++17 progression_sieve.cpp -o progression_sieve
    ./progression_sieve 74 2391 136 199 2000 4000000 > sieve-7.txt
    ./progression_sieve 37 2177 666 930 2000 4000000 > sieve-3.txt
    ./progression_sieve 3573 83339 12460 83338 2000 4000000 > sieve-3-7.txt
    python replay_progressions.py sieve-7.txt sieve-3.txt sieve-3-7.txt
