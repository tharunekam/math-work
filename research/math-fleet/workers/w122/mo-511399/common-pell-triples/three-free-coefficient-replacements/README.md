# Three freely varying coefficients at three prescribed inputs

Take any three of the five verified inputs on any of the eleven curves in the five-input catalog, or any three on Sadowski’s t=9932 curve. Among **all** integer triples 1≤a<b<c≤250000, exactly three alternatives to these source models give squares at the prescribed three inputs.

| Source coefficients | Prescribed inputs | Other coefficients | Verified positive inputs of the other model |
|---|---|---|---|
| (1,2,53) | 1,8,25 | (2,15,767) | 1,8,25,416 in the raw height search |
| (1,2,53) | 1,12,25 | (53,80,106133) | 1,12,25 |
| (1,5,26) | 1,4,24 | (5,1457,30602) | 1,4,24 |

The last two complete fixed-curve results come from separate unrestricted effective Pell-orbit runs. Their exact ordinates are 21546, 882973, 2653326 and 16362, 122409, 1762849, respectively. The first row lists four confirmed inputs only. The census covers all 120 source/signature combinations. There are eighty occurrences of source models within the coefficient bound and three occurrences of alternative models. All twelve source triples and their input lists, including Sadowski’s 24-digit input, are embedded in the verifier.

At a prescribed height h, let d(a,h) be the positive squarefree kernel of 1+ah. In a valid coefficient triple the product of the three kernels is a square. If a prime p occurs in the kernel of one column, it occurs in exactly one of the two other kernels. Since p cannot divide h, coefficients whose kernels contain p are congruent modulo p. The squarefree union of the kernel primes for a given coefficient therefore divides the product of its two coefficient differences. At the smallest coefficient a it is at most (M−a)². At any coefficient a it is at most max(a−1,M−a)².

The first computation used this condition simultaneously at all three heights, followed by a lookup in the table of triples of squarefree kernels. At the two largest fifth heights it used two ordinary columns and an exact integer square test at the third height. A second implementation in `verify.mjs` uses the latter approach for every signature. For two selected heights h,k it sieves every coefficient a≤M, dividing out prime powers in the congruence a≡−1/h (mod p), and similarly for k. It sieves through the smaller of M and the square root of the maximum column value. A remaining prime larger than M cannot occur in a valid kernel; when all primes up to M were sieved, any remaining cofactor must be a square. The verifier discards precisely these obstructions.

For each possible smallest coefficient a, choose the largest available odd-exponent prime p in either of its two kernels. Enumerate b>a congruent to a modulo p with p in the kernel at that selected height. Exactly one of the other two coefficients plays this role. For each of the two heights the required kernel at c is (d(a)/g)(d(b)/g) with g=gcd(d(a),d(b)). An ordered lookup finds every c>a distinct from b. If both kernels at a equal one, enumerate unordered pairs with equal kernel vectors. Every accepted pair projection undergoes exact integer square testing at the third height. Across all twelve source lists this independent route produced 1,685 candidate pair projections and recovered all 83 incidences. All three coefficients vary independently within the specified range.

Run `node verify.mjs` for the stated bound. The optional integer argument changes the search bound. The entry point first checks its output against all 485100 direct scalar field/triple tests in three independent small cubes. The catalog of twelve sources is a selected input set.
