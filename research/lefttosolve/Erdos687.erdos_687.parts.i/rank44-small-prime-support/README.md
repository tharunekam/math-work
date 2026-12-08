# Rank 44 moduli with Jacobsthal spacing at least 616

At least **40 distinct prime factors are below 307** in any positive integer with exactly 44 distinct prime factors and a coprime gap of width at least 616. This is sharp: the explicit 40-prime assignment leaves four sites, and any four distinct primes at least 307 complete an actual gap of width 616. The 40-prime support and its half-interval assignment are unique up to reflection. This makes the leading constants for both counting functions explicit.

## Restricting the number of small factors

A gap of width 616 means that 615 consecutive integers can be covered by one residue class per prime. The compulsory-prime theorem in the companion directory shows that 2 and all primes up to 23 occur. Removing the 2-row leaves at least 307 consecutive positions after scaling by two; it suffices to use 307 of them. Conversely, a cover of 307 half-indices gives a cover of 615 ordinary integers after inserting the 2-row. A prime at least 307 can meet at most one of the half-indices.

Fix the seven primes 3 through 19. By the Chinese remainder theorem their classes have the form `-a mod p`, so the remaining sites are the integers `1 ≤ x ≤ 307` with `gcd(a+x,4849845)=1`. Reflection pairs a with `-a-308 mod 4849845`. The eight fixed rows, including 2, leave 36 slots. For a remaining prime q let M(q) be the largest number of surviving sites in one q-class. If at most h further primes are below 307, coverage requires the survivor count to be at most

    36 + (M(23)-1) + sum of the largest h-1 values of M(q)-1 over q=29,...,293.

Here q ranges through the primes. Each singleton row gives the baseline contribution 1. Each selected small row can add at most M(q)-1. Since 23 is compulsory it uses one of the h slots.

For h=31 the inequality leaves exactly 58,979 of 2,424,923 reflection representatives. For each remaining representative the exact search chooses or skips each of the remaining small primes and tracks both the unused row count and the unused small-row count. At a search node, sorting the maximal remaining row occupancies bounds the number of sites that can still be covered. Each already fixed compulsory row must keep at least two possible private sites. For optional small prime rows the same restriction holds after selecting a cover with the fewest small prime factors: a small optional row with at most one private site can be exchanged for a previously unused prime larger than 307, assigned to that site. This preserves coverage and all compulsory assignments while reducing the number of small primes. The search therefore decides an at-most-h condition.

The exact negative search on the 58,979 candidates visits 552,741 nodes in total, at most 9,166 for one representative. Every branch is resolved. The frozen JSON gives every nontrivial phase and node count. The C++ replayer checks the residue classes in descending order and tests absence last, in contrast to the generating JavaScript's ascending classes and early absence branch. The result excludes any modulus with no more than 39 small factors.

## Four freely chosen prime factors

The assignment in `four-large-prime-family.json` consists of 39 distinct odd primes below 307 and one residue for each. Direct enumeration on the 307 half-indices leaves exactly 134, 153, 168 and 194 uncovered. Both half-endpoints 0 and 308 are uncovered by those rows. On the ordinary interval use residue 1 modulo 2 for the odd positions, and double each of the recorded residues for the odd prime rows. The four holes may be assigned respectively to **any four distinct primes at least 307**. Each repair misses both half-endpoints because the distances from its hole to 0 and 308 are positive and below 307. The Chinese remainder theorem realizes the simultaneous classes as divisibility after one translation. For the concrete choices 307, 311, 313 and 317, direct inspection gives exactly the two uncovered ordinary positions 0 and 616 and 1,184 total residue incidences.

## Counting moduli

Let A(X) count positive integers n≤X with exactly 44 distinct prime factors and a gap of width at least 616 between consecutive integers coprime to n. Let A_sf(X) count the squarefree subfamily. There are positive constants C and C_sf such that

    A(X)    ~ C    X (log log X)³ / log X,
    A_sf(X) ~ C_sf X (log log X)³ / log X.

Here is an exact finite description of the coefficients. For a set F of primes below 307, call F eligible if 2 belongs to F and there exist residue assignments for the odd primes in F leaving at most 44−|F| of the 307 half-indices uncovered. This determines eligibility independently of the actual larger primes: each of them can cover at most one half-index, and any distinct large primes can be assigned to the prescribed holes. Conversely, if j=44−|F| such primes are allowed, the cardinality bound is necessary. Only finitely many F exist. The exhaustive upper bound forces |F|≥40, and the new construction realizes |F|=40, so the largest attainable j is exactly 4.

Let the sums below run over all eligible 40-element F. Then

    C    = (1/6) sum_F product_{p in F} 1/(p−1),
    C_sf = (1/6) sum_F product_{p in F} 1/p.

Landau's fixed-rank prime-factor estimate counts integers with j distinct large prime factors by `X (log log X)^(j−1) / ((j−1)! log X)`. The corresponding squarefree estimate has the same main term. Excluding the finitely many smaller primes preserves the leading coefficient. For an unrestricted modulus, sum over all positive valuations on F. Terms with finite-part product a>sqrt(X) contribute O(X^(3/4)) since the sum of a^(-1/2) over this finite-prime semigroup converges. For smaller a, Landau's upper estimate gives a dominating constant times 1/a after division by the main scale. Summing 1/a over the positive valuations on F gives the first product. For squarefree moduli, a is simply the product of F. The terms with 1≤j≤3 have lower log-log order, and j=0 has at most polylogarithmically many moduli. The explicit family proves both coefficients positive. The sum has exactly one term, as shown in the complete extremal classification below. Every four-large-prime modulus in that term has maximum gap exactly 616, with precisely 48 gap starts per radical period. [Proof of the frequency and upper-tail estimate](sharp-spacing-frequency.md).

## The unique support and the two constants

Write $F$ for the primes in `four-large-prime-family.json`, including 2. A rank-44 modulus with four prime factors at least 307 has a coprime spacing of at least 616 if and only if its forty smaller prime factors are exactly $F$. Positive exponents on all forty-four factors are arbitrary.

With `D = 508530499258306860310153473763139443512017828059514104483704711881490`, the leading constant for squarefree moduli is exactly `1/(6D)`. For all moduli the constant is `1/(6φ(D))`. In particular the respective denominators are

| Count | Denominator of the leading constant |
| --- | ---: |
| Squarefree | 3051182995549841161860920842578836661072106968357084626902228271288940 |
| All positive moduli | 329330775271435124207589924834655152603081000672687067181875200000000 |

Both constants multiply `X (log log X)^3 / log X` with natural logarithms.

For the necessity argument, fix any solution with precisely forty small labels. Each odd small row must have at least two sites covered by that row alone. A row without two such sites can be replaced by a fresh prime above 307 while continuing to cover the interval, which contradicts the established lower bound of forty small primes. A large row covers at most one half-site and has to cover one privately, since the rank-43 maximum spacing is 610. The same two-private-site condition applies to every future small row during enumeration. If a currently chosen row has only two possible private sites left, every future row must spare both. All presently uncovered sites lacking any admissible future small class of size at least two must be assigned to the four large rows.

The first capacity sieve leaves 160,669 of the 2,424,923 reflected early phases. Direct branch enumeration closes all but 141. The next pass closes 125 more. For each of the remaining sixteen early phases the proved compulsory primes 23 and 29 give 667 disjoint choices. Of the 10,672 choices, 29 need further search. The final enumeration gives one assignment, at nine-prime CRT phase 719116793. Its restriction to the seven-prime period is 1339733. The missing four half-sites are 134, 153, 168 and 194.

`unique-extremal-core.json` contains the phased enumeration and its references. `unique.cpp` performs a separate single traversal from every seven-prime phase. It visits residues in descending order, permits skipping a label only above 29, and compares the unique output directly with the physical construction. `replay-deep.mjs` independently enumerates the final 29 subproblems using their physical sites. The previously published full fixed-slot checker establishes the 40-prime lower bound used in these tests.

Sources: E. Landau, *Handbuch der Lehre von der Verteilung der Primzahlen*, vol. I, pp. 203–211; N. H. Bingham, [analytic number theory notes](https://www.ma.ic.ac.uk/~bin06/M34PM16-Analytic-Number-Theory/m3pm16div.pdf). The primorial vectors and their provenance appear in the companion `compulsory-primes-beyond-rank-43` packet.
