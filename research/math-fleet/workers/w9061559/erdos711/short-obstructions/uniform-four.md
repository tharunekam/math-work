# A uniform fourfold finite lower bound

Let `F(n)` use Erdős and Pomerance's open right endpoint. For every positive integer `n`,

    F(n) ≥ 4n − 1827.

This is a quantitative finite bound. The Chen–Korsky asymptotic lower bound eventually exceeds every fixed multiple of n. The present proof covers every cap, makes the additive constant explicit, and supplies finite arithmetic data for checking it.

## Translated templates

Each line of `translation-templates.dat` gives a row count and that many pairs `(h,x)`. At cap N the row's divisor is d=N+h. Its first designated multiple is at relative coordinate x. The preceding and following designated neighbors lie at x−d and x+3d, so the interval strictly between

    L = max_i (x_i − d_i),     R = min_i (x_i + 3d_i)

has only the three possible hits x, x+d and x+2d per row. The checker verifies at N=100 that all d are positive and distinct, that every designated position lies between L and R, and that the three clusters are separated. It checks that their joint cardinality is smaller than the number of rows. When N increases by b, the clusters shift by 0, b, 2b, while the boundaries shift by −b and 3b. These properties therefore persist for every N≥100. For each template define its loss c=4N−(R−L+1), independent of N. The 24 templates have 20 or 21 rows, with losses in {99,103,111,119}.

The coordinates are realized by a common integer translation z precisely when z≡−x_i mod (N+h_i) for every row. For positive distinct moduli, the generalized Chinese remainder theorem makes this equivalent to gcd(N+h_i,N+h_j) dividing x_i−x_j for every pair. Any incompatible prime power q divides h_i−h_j but does not divide x_i−x_j. Such a pair excludes N≡−h_i mod q. Conversely, any cap that avoids all excluded residues has a common translation. Adding a common period makes its offset nonnegative. The bad window contains R−L−1 slots, giving F(N)≥ R−L+1 = 4N−c.

## A complete periodic sweep

For each prime p through the largest row difference, the C++ checker exhausts every relevant power of p and forms the allowed residue set. It computes the shortest prime-power period of that mask. Every reduced period for these data divides

    P = 2·3·5·7·11·13·17·19·23 = 223092870.

The program enumerates every compatible combination of residues by successive coprime CRT steps. At residue r it stores the smallest loss c(r) among templates allowed there. Missing entries have infinite loss. Since F is nondecreasing, an estimate F(N−1)≥4(N−1)−g supplies F(N)≥4N−(g+4). Thus the best deficit propagated from the templates follows the exact recurrence

    g(N) = min(g(N−1)+4, c(N mod P)).

The independent certificate in `tensor-96.json` gives F(99)≥285, so g(99)=111 is valid for the initial sweep. The checker exhausts N=100 through 2P−1. The maximum deficit is 1827 in both the first partial period and the following full period. It occurs at 1568502 and 224661372. The deficits at N=P−1 and 2P−1 both equal 379. Determinism of the recurrence, together with the P-periodic caps, proves the same bound for all later N. For 1≤N<100 the right-hand side 4N−1827 is negative.

Exactly 5717721 residues have a template. Their outermost residues are 5 and 223092799, yielding the circular gap 76. The largest circular gap is 432. The weighted recurrence includes the different losses at each allowed residue.

## Reproduction

    c++ -std=c++17 -O3 -Wall -Wextra -Werror union_sieve.cpp -o union_sieve
    ./union_sieve translation-templates.dat
    node verify_union.mjs translation-templates.dat
    python3 verify_tensor.py tensor-96.json

`union-sieve.log` stores the C++ output. A separate implementation used a wheel of length 30030. It enumerated the admissible initial wheel residues, tested the remaining primes along each progression, and reproduced the extrema, counts, circular gaps and both end-of-period values. The objective is the lower bound from this particular list of templates; the computation imposes no upper bound on F.
