# Complete search by decimal width

For a positive input with at least one prime divisor, write its sorted
factorization as a prefix of smaller prime powers followed by q^e. A
prefix is described by its product F, its decimal encoding C and the
width w of that encoding. The empty prefix is (1,0,0). The greatest
prime q exceeds every prime already used. Its exponent e is positive.
If q has L decimal digits and e has E, the fixed-point equation reads

    F q^e = C 10^(L+E) + q 10^E + e.                        (1)

The executable accepts a decimal width D and takes N=10^D-1. It
recursively enumerates exactly the prefixes that could precede a final
distinct prime. Suppose the next nonterminal prime is p, occurring a
times. A larger prime and its positive exponent must follow. Product and
decimal width therefore imply both necessary inequalities

    F p^a (p+1) <= N,
    w + digits(p) + digits(a) + digits(p+1) + 1 <= D.

The initial prime sieve through 10^floor((D-2)/2)-1 contains every
possible nonterminal prime, since digits(p+1)>=digits(p). Each recursive
child uses a strictly larger prime and each exponent starts at one. The
test for a terminal factor is also made at the empty prefix.

For e=1 the earlier exact equation (F-10)q=10C10^L+1 gives the only
candidate integer of width L, including the proved ratio bound and the
necessary last digit. F=1 cannot satisfy (1) with e=1. For e>=2, the
lower bound q_min (two for an empty prefix, otherwise the previous prime
plus one) forces F q_min^e <= N. This gives the finite loop over e. For
each admissible width L the right side of (1) has the form Bq+T with
B=10^E, T=C 10^(E+L)+e. The inequality Fq^e>=Bq+T is monotone in
q>=1, by writing it Fq^(e-1)>=B+T/q. Binary search identifies the first
possible crossing; the program checks the equality separately. If the
lower endpoint is the whole width's 10^(L-1) and already lies above the
crossing, all later widths also lie above the crossing. Scaling q by ten
at that endpoint multiplies the left side by 10^e while replacing the
right side R by 10R-9e. A partially truncated first width does not use
this shortcut. The final integer q is tested by complete trial division.

Numerical products before comparison use 128-bit integers. Width alone
bounds every stored full number and every compared right side by N.
The greatest possible nonterminal prime is below 10^8 at D=18. A partial
power in the comparison loop is multiplied again only when no greater
than N; final candidates are at most 10^18-1.

The D=16 run enumerated 99,099,610 prefixes, 50,011,824 eligible
terminal-width cases and 9,409,452 binary-search brackets. Its only
integer root has F=32, C=25, q=9, e=2; 9 is composite. This excludes
every n from 2 to 9,999,999,999,999,999 inclusive.

The D=6 independent Python replay enumerates all 8,463,908 admissible
terminal configurations directly, without width pruning, modulus bounds
or binary search. It finds exactly the same single composite node as the
C++ solver. The D=12 and D=14 runs are archived for staggered replay.

    g++ -O3 -Wall -Wextra -std=c++17 decimal_frontier.cpp -o decimal_frontier
    python direct_crosscheck.py 6 --binary ./decimal_frontier
    ./decimal_frontier 16 trace
