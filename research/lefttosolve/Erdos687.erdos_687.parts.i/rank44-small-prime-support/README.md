# Rank 44 moduli with Jacobsthal spacing at least 616

At least **40 distinct prime factors are below 307** in any positive integer with exactly 44 distinct prime factors and a coprime gap of width at least 616. Conversely, the primorial example in this packet has two replaceable prime factors: 149 and 179 may be replaced by any two distinct primes at least 307. These conclusions give upper and lower counting bounds for integers with such a gap.

## Restricting the number of small factors

A gap of width 616 means that 615 consecutive integers can be covered by one residue class per prime. The compulsory-prime theorem in the companion directory shows that 2 and all primes up to 23 occur. Removing the 2-row leaves at least 307 consecutive positions after scaling by two; it suffices to use 307 of them. Conversely, a cover of 307 half-indices gives a cover of 615 ordinary integers after inserting the 2-row. A prime at least 307 can meet at most one of the half-indices.

Fix the seven primes 3 through 19. By the Chinese remainder theorem their classes have the form `-a mod p`, so the remaining sites are the integers `1 ≤ x ≤ 307` with `gcd(a+x,4849845)=1`. Reflection pairs a with `-a-308 mod 4849845`. The eight fixed rows, including 2, leave 36 slots. For a remaining prime q let M(q) be the largest number of surviving sites in one q-class. If at most h further primes are below 307, coverage requires the survivor count to be at most

    36 + (M(23)-1) + sum of the largest h-1 values of M(q)-1 over q=29,...,293.

Here q ranges through the primes. Each singleton row gives the baseline contribution 1. Each selected small row can add at most M(q)-1. Since 23 is compulsory it uses one of the h slots.

For h=31 the inequality leaves exactly 58,979 of 2,424,923 reflection representatives. For each remaining representative the exact search chooses or skips each of the remaining small primes and tracks both the unused row count and the unused small-row count. At a search node, sorting the maximal remaining row occupancies bounds the number of sites that can still be covered. Each already fixed compulsory row must keep at least two possible private sites. For optional small prime rows the same restriction holds after selecting a cover with the fewest small prime factors: a small optional row with at most one private site can be exchanged for a previously unused prime larger than 307, assigned to that site. This preserves coverage and all compulsory assignments while reducing the number of small primes. The search therefore decides an at-most-h condition.

The exact negative search on the 58,979 candidates visits 552,741 nodes in total, at most 9,166 for one representative. Every branch is resolved. The frozen JSON gives every nontrivial phase and node count. The C++ replayer checks the residue classes in descending order and tests absence last, in contrast to the generating JavaScript's ascending classes and early absence branch. The result excludes any modulus with no more than 39 small factors.

## Counting moduli

Let A(X) count n≤X with 44 distinct prime factors and Jacobsthal spacing at least 616. There exists an integer d between 2 and 4 and constants C and C' greater than zero such that

    A(X) ~ C X (log log X)^(d-1) / log X.

The squarefree subfamily has the same d, with constant C'. In particular A(X) is bounded above by a constant times `X (log log X)^3 / log X` and below by a positive constant times `X log log X / log X`.

To see this, let F be the exact set of primes below 307 dividing n, and put j=44−|F|. Write F as eligible if its residue classes can leave at most j of the 307 half-indices uncovered, with 2 supplying the other parity. This property of F decides eligibility for every choice of its j distinct remaining prime factors ≥307: assign them to the uncovered sites and use any remaining rows freely. Only finitely many F are possible. Let d be the largest j arising from an eligible F. The exclusion above gives d≤4. For the primorial assignment supplied here, deleting the rows of 149 and 179 leaves exactly half-indices 140 and 158 uncovered. This gives d≥2.

Landau's fixed-rank prime-factor estimate counts j distinct large prime factors by `X (log log X)^(j-1) / ((j-1)! log X)`. Excluding the finitely many smaller primes preserves the leading coefficient. The coefficient for j=d is the sum over eligible F with |F|=44−d of `1/((d−1)! product_{p in F}(p−1))`. For squarefree integers, replace each `p−1` in that product by p. For the unrestricted coefficient, sum over all positive exponents on F. Terms with fixed-part product a>sqrt(X) contribute O(X^(3/4)) because the sum of a^(-1/2) over the finite prime support converges. For smaller a, Landau's bound allows domination by a constant times 1/a after dividing by the main scale. Terms with no large prime divide a finite-support smooth semigroup and have polylogarithmic count.

Sources: E. Landau, *Handbuch der Lehre von der Verteilung der Primzahlen*, vol. I, pp. 203–211. A concise statement for the distinct-factor convention appears in N. H. Bingham's [analytic number theory notes](https://www.ma.ic.ac.uk/~bin06/M34PM16-Analytic-Number-Theory/m3pm16div.pdf). The original primorial vector and provenance are in the companion `compulsory-primes-beyond-rank-43` packet.
