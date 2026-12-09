# Six-term progressions in a prescribed residue class

Fix an odd prime $p$ and a positive modulus $M$. For every bound $L$ there is an arithmetic progression of six odd integers, all congruent to $p+2$ modulo $M$, that use this same prime in Sun's original representation. Its first term and its common difference both exceed $L$. The difference is a multiple of $M$.

The known six-term family has first offset $F_{6j+11}+F_{3j+4}^2$ and difference $F_{6j+12}$. Choose $j+2$ to be a large multiple of a period of consecutive Fibonacci pairs modulo $2M$. At indices $3j+6$ and $6j+12$, each pair is $0,1$. Running the recurrence backward gives $F_{3j+4}=-1$ and $F_{6j+11}=1$ modulo $2M$. Thus the first offset is $2$ and the common difference is $0$ modulo $2M$. All six translates have the required residue and parity. The known family supplies all six pairs of eligible Fibonacci indices. Unbounded growth follows from $n\le F_n$ for $n\ge5$.

If $a$ is coprime to $M$, Dirichlet's theorem supplies arbitrarily large primes $p\equiv a\pmod M$. Consequently the preceding progressions exist in the class $a+2$ even with any prescribed lower bound on their common prime, first input, and difference.

The finite fast-doubling replay tests 1,000 moduli, four period multiples for each, and each of the six original pairs. The general sources are in ModularOddSix.lean and the original pair-period and six-family files. The separate native checker rebuilds them against the catalog's Lean 4.33.1 and Mathlib pin. 

For this family there is also a restriction on its attainable starting offsets. Write $x$ for that offset and $d$ for the difference. Then $d$ divides $(x^2-4)(25x^2-196)$. In particular an odd prime $q$ dividing $d$ forces one of $x=2,-2$ or $5x=14,-14$ modulo $q$. The identity is derived in SixStepPolynomial.lean using the Fibonacci doubling formulas and Cassini's determinant. Its scope is the six-term family of offsets above.
