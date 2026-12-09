# Explicit denominator classes for Sierpiński's equation

Within the progression $p=1$ modulo 16,380, these positive integral certificates cover at least 97.0590829146% of the residue classes modulo the full common period. The two components match at $p=1$ modulo 278,460.

Sixteen of the seventeen lifts modulo 17 have explicit polynomial triples. Substitution gives positive $x,y,z$ with $5xyz=p(yz+xz+xy)$. The original pinned Lean 4.33.1 kernel accepted this entire component and reported only propositional extensionality. Its original compiler receipt is included.

For $p=1$ modulo 278,460, there are 5,858 sufficient quadratic classes at 1,191 distinct primes between 139 and 64,609. A row supplies $q,r,t$ with $p=r$ modulo $q$, $r^2+5t=0$ modulo $q$, $5t$ dividing $q+1$ and $5t$ dividing 278,460. QuadraticDivisor.lean turns those conditions into a positive integral triple. The row checker verifies all roots, disjointness within each prime and trial division of every prime modulus through 254. QuadraticMajorityCover.lean applies the divisor construction to every accepted row.

Let $Q$ be the product of all 1,191 prime moduli, and let $U$ be the product of the respective numbers of unmatched classes. The exact integer comparison $2U<Q$ holds. By the Chinese remainder theorem the only uncovered classes within the first progression occur in one of the seventeen lifts, in exactly $U$ of its $Q$ classes. The excluded fraction is consequently $U/(17Q)$. The integer inequality $34U<17Q$ shows the covered fraction exceeds $33/34$. The actual numerator and denominator products, each with thousands of digits, are in the JSON record. Fractions throughout use all residue classes of the indicated arithmetic progressions.

Run `node quadratic-majority.mjs` to reconstruct the relationships from the sieve. The Windows native checker for the quadratic table and the Intel verifier for its implication and the combined result are recorded separately from the accepted modulus-17 proof.
