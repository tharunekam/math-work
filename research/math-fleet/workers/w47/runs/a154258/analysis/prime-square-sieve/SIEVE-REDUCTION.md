# Screened residuals in the canonical tail

The new candidate reduces the registered `oeis-a154258.R1.H2.R1.H2` (all inputs above 450). Its two hypotheses remain open. The original prime witnesses imply both statements. Conversely a screened residual is prime unless it is the square of the unique prime at the lower end of the shell. The second statement supplies a different screened residual on just those inputs where that square is an eligible candidate. No previously proved finite prefix or larger numerical cutoff occurs in either statement.

In detail, fix m² ≤ n < (m+1)². Consider a residual r that is odd, is at least 3, and uses a pair of Fibonacci indices greater than 1 with at least one Fibonacci value odd. Each shift is at least 2, so r+2≤n. Suppose every nontrivial proper divisor of r is ≥m. If r is composite, write r=q b with q its least prime divisor and q≤b. Then q≥m and q²≤r<(m+1)², which forces q=m. If b≥m+2 then r≥(m+1)²−1, impossible since r+2≤n. If b=m+1 then r is even. Hence r=m² and m is prime. In particular there is at most one distinct composite survivor at each n, independent of the number of index pairs representing its shift. All primes pass the proper-divisor sieve, even the primes below m.

Write A(y) for the number of distinct eligible shifts F_s+F_t²≤y. Up to X the set of possible obstructions from odd prime squares is counted *exactly* by

    E(X) = sum over odd primes p≤sqrt(X) of A(min(2p,X−p²)).

The shell p²≤n<(p+1)² permits exactly the translated shifts h≤2p. The cutoff X adds h≤X−p², and different p give disjoint shells. For each p choose k_p≥1 with F_(6k_p)≥min(2p,X−p²)−1 (use truncated subtraction). The stock periodic residue bound on [2,y] gives A(y)≤24k_p²−13k_p, also A(y)≤max(y−1,0). This is an explicit finite bound for every X and every individual shell. If A(y)~(4/9)(ln y/ln φ)², partial summation over primes gives E(X)~2 sqrt(X) ln(X)/(9(ln φ)²). Replacing the last potentially truncated shell with the full shell costs O(log²X). Thus H2 applies on a set of density zero. The H1 conjecture still carries the original difficulty off that set.

Two independent enumerations at X=2,000,000 give 17,868 possible odd-square exceptions, exactly 92 through 450 and 17,776 in the registered tail. The first tail input is 531=23²+2. These are possible square survivors; the count does not assert the absence of a prime witness at any one of them.

The checker candidate is a single reduction file, with an additional theorem of necessity for both components. It awaits the unmodified official checker on pinned canonical base 96e8084fb63743d4fb2f18bce90ecd2bf82b4a29. The research record is not a signed submission or a proof of H1 or H2.
