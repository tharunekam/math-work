# Prime reductions for the two weighted branches

For positive $n$, write $B_1(n)$ and $B_n(n)$ for the two divisor branches in the registered weighted conclusion. This module reduces three exact classifications, independently, to the single prime class $p\equiv1\pmod5$.

| Desired classification on all positive inputs | Equivalent prime condition |
| --- | --- |
| First branch holds exactly outside 1, 2, 5, 10 | First branch at every prime congruent to 1 modulo 5 |
| Second branch holds exactly outside the powers of 5 (including 1) | Second branch at every prime congruent to 1 modulo 5 |
| At least one branch holds exactly outside 1, 5 | At least one branch at every prime congruent to 1 modulo 5 |

For an odd prime in the other three nonzero classes, use $x=\lfloor p/5\rfloor+1$, whose offset is 1, 2 or 3. At offset 3, $x$ is even. The divisors 1 and 2 give the first branch and one of the pairs (2,1) and (1,1) gives the second according to $p\bmod3$. At offset 2 the pair (1,1) works for both. At offset 1 all weighted divisibilities hold. Take the relevant witnesses to multiples by the two separate scaling laws. The only remaining inputs for the first branch have shape $2^a5^b$. A multiple of 4 or 25 has a first-branch witness, and the other four numbers fail. For the second branch the two-scale normal form excludes every power of 5. For the disjunction, 2 has a second-branch witness and every $5^e$ with $e\ge2$ has a first-branch witness.

The direct exhaustive replay covers all 5,761,455 primes at most 100,000,000 and 5,939,398 admissible offsets. The only first-branch misses are 2 and 5; the only second-branch miss is 5. The largest minimum offset was 49 in each branch. A first example is $p=7,122,781,x=1,424,566,a=293,b=1$ in the first branch and $p=49,555,801,x=9,911,170,a=291,505,b=17$ in the second. Both algorithms examine candidate first denominators in ascending order. The first enumerates all positive divisors using the least prime factor of $x$; the second enumerates attainable divisor residue classes from the factorization, using segmented primality screening. For each expected obstruction the entire admissible window is inside the search bound.

The numerical range is a separate arithmetic check. The three equivalences quantify over every positive integer and do not use the numerical table as an axiom.
