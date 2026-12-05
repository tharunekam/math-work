# All irredundant congruence covers by up to four odd primes for prime plus a Fibonacci square

Fix the parity of z. Each irredundant covering system is a collection of distinct odd primes p and one residue r_p per prime such that every t≥2 with z−F_t² odd satisfies F_t²≡r_p (mod p) for some p, with no removable column. The census has no bound on the size of any prime.

| Parity of z | Covers with three primes | Irredundant covers with four | Largest prime in census | Longest complete state period |
|---|---:|---:|---:|---:|
| even | 4 | 43 | 2521 | 192 |
| odd | 14 | 265 | 10749957121 | 288 |

There are no covers with fewer than three primes. The two attached parity files give every assignment, combined CRT residue, squarefree even modulus and exceptional prime equality. Of these 326 minimal configurations, 322 give entire missing progressions. In exactly four, a single prime, 31, can still represent infinitely many members. Respectively, z is 6466 mod 10230 or 47386 mod 83886 (even, t≡20,40,80,100 mod 120); or 31 mod 10230 or 31 mod 83886 (odd, t≡0,60 mod 120). Every representation on any of those four progressions has prime 31. A large Fibonacci square does not invalidate the congruence restriction.

## Exact theorem for odd moduli

For any odd positive modulus M with at most four distinct prime divisors, a residue a mod M contains no prime plus a Fibonacci square (allowing 2) **if and only if** (a,M) lifts one of the following:

| Modulus m dividing M | Allowed residues of a mod m |
|---:|---|
| 987 | 385 |
| 6765 | 154, 1189, 1681, 1936, 4090, 5380 |
| 532749 | 456421 |
| 2178309 | 435220 |

Every other such progression has arbitrarily large prime-plus-square values with one fixed Fibonacci index and infinitely many distinct primes. To see necessity, take both parity lifts modulo 2M. A shift whose residual is coprime to 2M gives infinitely many prime representatives by Dirichlet. If neither parity has one, extract a minimal subcover from each using only primes dividing M and the prescribed residues of a. Join compatible pairs of census entries, retain unions with at most four primes and remove redundant extensions. There are nine remaining patterns. Their complete periods rule out equality to any dividing prime, including 2. This proves sufficiency and handles arbitrary exponents in M.

For even M, the two attached parity tables give the equally effective exact test. If no minimal pattern is contained in the prescribed residues of M, Dirichlet gives the same infinite fixed-index conclusion. If a pattern is contained, all possible representations must use one of its exceptional primes over the listed index classes. For the four exceptional rows, test 31+F_t²≡a mod M over one full Fibonacci state period and the displayed index classes. Every successful index repeats infinitely. This distinguishes progressions with no representations from progressions with a fixed prime and an infinite sparse set of representations.

## Proof that the census has no missing large prime

Start from an empty set S of columns, with k places left in the prime budget. Test S on the eligible square sequence. If S covers it, record S and verify a complete Fibonacci period. Otherwise uncovered indices recur periodically, and the corresponding integer squares are distinct. Choose k+1 uncovered indices. In any k-column extension at least two of their squares must be hit by the same new prime. That prime divides (F_i−F_j)(F_i+F_j), and its residue is forced. Factor the two smaller integers for every pair and recurse on each new column. With one place left, take the gcd of differences on up to 36 missed indices first, preserving every possible solution. Memoize equal column sets, then discard all covers containing a proper subcover. This proof only uses finiteness of each branch, injectivity of the integer shifts and residue-periodicity. In particular it gives an effective finite enumeration for every fixed prime budget, even before any prime-size bound is available. For the actual two-index A154258 grid, any escape reappears with its first index translated by the joint Fibonacci period, furnishing arbitrarily many distinct integer shifts. The same finiteness proof applies in both parities.

The four-prime census processed 424 and 3040 distinct partial systems for even and odd rows. Every potential terminal cover underwent a complete modulus-state replay; every negative branch had explicit missed indices. No branch exceeded the search horizon without resolution. Factorization used deterministic primality up to 2^64; every prime used was within that deterministic range, even when the initial composite exceeded it. The computation supports the one-coordinate classification above. The full A154258 conjecture still requires a prime on the two-coordinate grid for each individual n.
