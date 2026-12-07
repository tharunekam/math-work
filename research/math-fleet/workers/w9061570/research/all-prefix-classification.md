# All possible terminal-prime lengths for a prefix at most 100 million

Let n=Fq with q its greatest prime and multiplicity exactly one. With
C the encoded factorization of F and L the number of digits of q, equality
is equivalent to (F-10)q=10C*10^L+1, provided q is prime and larger
than the previous prime. Write d=F-10. The digit requirement forces
10C<d<=100C and gcd(10C,d)=1. Conversely these inequalities ensure the
integer q has the stated width, since q>10^(L-1) and q<=10^L-1 when the
quotient is integral. The only upper-end equality issue would give q=1,
already excluded by the ordering test.

The complete factor-prefix sieve through F=100,000,000 leaves 4,805
eligible prefixes. Modular exponentiation reduces each prefix to
10^L=-1/(10C) mod d. The period is the multiplicative order of 10 mod d.
Baby-step/giant-step enumerates the entire cyclic subgroup. Exactly 937
prefixes produce an integral progression and 3,868 do not. Of the 937
only eleven have an admissible first length at or below 20,000, already
covered by the direct GMP test. The certificate lists every first length
and exact period. It does not assert prime occurrence on any progression.

Each negative result has a separate local certificate. For 3,351, some
divisor m of d and positive o have 10^o=1 mod m but the target's o-th
power is different from one, ruling out a logarithm. For the other 517,
two divisors m1,m2 give exact orders o1,o2 and corresponding valid logs
i1,i2 that disagree modulo gcd(o1,o2). They cannot be restrictions of
one exponent. The verifier uses plain Python integer arithmetic, checks
orders by factoring o with trial division, independently reconstructs
each candidate prefix encoding, and accounts for every eligible prefix.

    g++ -O3 -std=c++17 prefix_search.cpp -lgmpxx -lgmp -o prefix_search
    ./prefix_search 100000000 1 list > prefix-100m-list.txt
    python all_prefix_periods.py prefix-100m-list.txt all-families-100m.csv
    python certify_absent_logs.py prefix-100m-list.txt all-families-100m.csv no-log-certificates.csv
    python verify_period_certificates.py prefix-100m-list.txt.gz all-families-100m.csv no-log-certificates.csv.gz

Separately the direct decimal algorithm completed D=18 over all numbers
of distinct primes. It visited 1,656,827,467 prefixes and 744,158,150
eligible terminal widths. Its unique integer terminal crossing was q=9.
Every fixed point n>=2 therefore has at least 19 decimal digits.

## Permanent prime obstructions

Among the 937 integral progressions, 457 have one fixed prime dividing every
quotient for every t>=0. Four further progressions have complete residue
covers: F=14441069 uses 7,13,193 on the three residue classes modulo 3,
while F=82356979,86053801,92627371 respectively use (7,19), (7,11) and
(7,13) on the two parity classes. The separate verifier computes each
initial numerator and its periodic difference modulo d times that prime,
then checks coverage of every residue. Consequently only 476 of the
937 progressions can possibly contain a prime. No surviving family
has a certified prime at this checkpoint.
