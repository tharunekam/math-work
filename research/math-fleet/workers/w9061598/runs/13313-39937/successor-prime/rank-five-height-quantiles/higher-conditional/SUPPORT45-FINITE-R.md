# The residual prime is less than 2^73 at support 45

Under the registered 13313/39937 rank-five hypotheses assume `ω(n)=45`. Write r for the fifth repeated odd prime and take the four other repeated bases to be 13313, 39937, F = 1238926361552897, and P = 93461639715357977769163558199606896584051237541638188580280321. The binary source implies r divides C = (2^3328+1)/((2^256+1)·13313·39937) and r ≡ 13313 (mod 39936). Then

    22169901989008384 < r < 9444732965739290427392 = 2^73.

The lower bound is from the separate unbroken residue progression certificate. This argument proves the upper bound. It leaves a finite middle interval; no existence assertion or global rank-six bound follows.

## The twenty-one small positions

Let T_b = 2^b−1. In addition to 2, the five repeated odd primes and the seven compulsory simple primes 3,5,7,19,31,223,607, exactly 32 simple primes divide n. If r ≥ 2^73, the first possible r-dependent simple has form at least 4r−1 ≥ T_75, and every one of the additional simples below T_75 belongs to the finite named forest. The companion README proves that at least 21 of the 32 fall below T_75.

The 59,212 complete profiles through T_69 include 188 with fewer than 21 entries. Take the first 21 entries of every sufficiently long row. Expand each of the 188 shorter profiles through T_75 until its first 21 entries have been recorded. At the twenty-first entry the search records the prefix even if its abundancy deficit would require still more entries below the same cutoff. The 1,232 visits to short rows produce 1,023 continuations. Removing identical vectors leaves 4,930 prefixes, all of whose entries belong to one 793-element set. Its union with the previously certified named T_63 pool introduces 414 additional labels. The array in first-21-union.json includes every one of them. Pseudoprimes can conservatively add candidates to the list.

## Excluding the same twenty-one positions from all eleven source choices

In the fixed-source decomposition eleven pairwise distinct simple primes can be selected. Four are primaries of A = (13313^64+1)/2 and B = (39937^64+1)/2, one is a primary of C, two are simple successor divisors of selected A and B primaries, and two arise at each of F and P. For either variable source choose two primaries of its squarefree layer if composite, or its primary and a simple divisor of the half-successor K if prime. Distinctness follows from unique supply of every simple prime. All eleven can be selected outside the complete named T_63 alphabet. We now enlarge the exclusions to cover the first 21 positions as well.

Let D be the product of the complete old alphabet, the seven core primes and the 414 additional labels, deduplicated. It has 20,761 factors and bit length 1,193,963. The three exact gcds of D with A,B,C are one. The prior T_75 primary calculation at aeb4d4e322ef80e1358a3998fe2c2e8f2e1e830c excludes the named labels dividing a relevant F/P layer. The primary positions can therefore be taken outside the 21.

For the two fixed secondaries, start from the archived Lucas trace V_E modulo A or B at a4a927d63c3be525105dc786d15987aebac92c38. The old smooth exponent already covers all old allowed prime powers to the required order. Extend it by e = (product of the 414 new labels)^16. Even the least new label raised to the sixteenth exceeds max(A,B)+1. The multiplicity of any new prime dividing q+1 for q dividing A or B is covered. From the old trace evaluate V_e(V_E) by the scalar Lucas doubling recurrence and independently by exponentiation in the quadratic algebra with a norm-one root. Both computations agree modulo the respective modulus. In each case gcd(V_e(V_E)−2,N)=1. For N=A take trace 9, and for N=B take trace 5. In each case the Jacobi symbol of its discriminant modulo N is −1, as checked in ../../fresh-successors.md. Select a primary q dividing N for which that discriminant is a quadratic nonresidue. If its successor were completely supported, q+1 would divide the covered exponent and the norm-one Frobenius argument would force the trace to be 2 modulo q. The selected primary for each fixed source therefore has an eligible secondary outside D.

For a prime variable layer M, K = (M+1)/2 is squarefree in the source allocation. Its exact sequence starts at (b+3)/4 for b=F,P and obeys K_next = 4K²−6K+3. For F the exponents 3 through 14, and for P the exponents 8 through 12, all give K/gcd(K,D)>1. The next values have bit lengths 1,642,921 and 1,686,420 respectively. They already exceed D and the positive sequences increase. This supplies an eligible secondary outside D throughout the remaining exponents. Each of the eleven source choices now avoids both the full old alphabet and every member of the first-21 set.

## The last distinct prime

The additional-prime bound in ../SPARE-HEIGHT.md is uniform over any selection satisfying precisely these eleven roles and the prior T_63 exclusions. In particular its fixed successor valuation bounds 438 and 490 cover every successor divisor t of q+1 for every q dividing the respective source. Reselecting of the two fixed and two variable secondaries does not alter these bounds. There is a further distinct simple prime at least T_163. It also avoids the 21 small entries. This gives at least 21+11+1=33 additional simple positions, although exactly 32 are available. Hence r < 2^73.

Run `node exclude-large-residual.cjs` from this directory to reconstruct the parent profiles, the 4,930 prefixes, both large-modulus trace computations and the variable half-successor comparisons. The mathematical packet is a finite integer research certificate. The registered original Lean reduction has its separate external signed receipt 64044; the two compact child reductions are tracked by their own official stock runs.
