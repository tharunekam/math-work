# Three exceptional periods have prime support contained in 2, 3, 5

For either input parity, any full modular cover of the admissible Fibonacci shifts with exactly three exceptional characteristics has **only 2, 3, 5 as prime divisors of the normalized periods of those three characteristics**. The background family can contain arbitrarily many regular primes, with arbitrarily large coordinate primes. Here T is the Fibonacci state period and d=T/gcd(T,6); an exception has d divisible by 4q for odd prime q, or by two different odd primes. The earlier files THREE-EXCEPTION-PRIME-SUPPORT.md and THREE-EXCEPTION-ELEVEN.md eliminated all prime divisors above seven. We eliminate seven by a strict comparison, 1885746653895886245943/2^72 > 19/49.

## Regular seven-primary survival

The prior file two-exceptions-seven.json gives an absolute surviving fraction of 1661272748429834579663/2^72 on every even-index mod-six phase, after arbitrary forbidden residues for all regular seven-primary characteristics. Within its third layer the following two primitive factors were previously charged as several possible prime characteristics:

| True period | Previously unclassified integer | Former slots | Exact maximum in the 343² grid |
|---:|---|---:|---:|
| 686 | 7197108309638972949020920202934083308037422199 | 5 | 6 |
| 2058 | 236738594118002062985369671622202815290141553094185076152490989341 | 7 | 2 |

Both are prime. The two archived proof graphs use 75 distinct verified prime nodes in total. The replay checks every prime predecessor and order witness. In an n−1 step, the known prime-power divisors of the order have product exceeding √n. In an n+1 step, take one trace t for all prime factors and work with a root X of X²−tX+1 modulo n. Check discriminant coprimality, X^(n+1)=1, and invertibility of X^((n+1)/l)−1 for every certified prime l of the divisor. The order modulo every prime factor of n is then a multiple of the certified product F. Separability and the reciprocal polynomial give order at most p+1 modulo the residue field or its quadratic extension at every p dividing n. The verified (F−1)²>n is impossible for any p≤√n. Thus n is prime.

For each new characteristic verify its exact state period, enumerate all 36 phase grids with 343² index pairs each, and count by actual shift residue. Replacing its previous slots with its actual maximum gives safe gains 93423755403379072342/2^72 and 131050150062672593938/2^72. The original per-slot charge was at least the documented geometric charge, and both old row improvements were strictly positive. Summing yields the new surviving fraction, about 0.3993223865.

## Exceptional seven-primary fibers

Fix a q=7 coordinate and all other coordinates on one phase. Partition higher seven-power exponents into cosets of the order-seven subgroup. Each fiber is a 7×7 grid with equation A u+B/u+C v+D/v=c, where AB/(CD)=−5. The centered, singly centered, and doubly injective cases refer to the two univariate trace maps. The background lower bound on the complete seven-primary coordinate remains valid independently of all other coordinates.

If both maps are centered, the previous certified cyclotomic norm census gives a generic maximum of four plus a complete list of exceptional residue fields. Fields where six hits are possible have p=43,281,461,601.

If precisely one map is centered, six indexed hits require all three nonidentity trace values z=ζ^i+ζ^−i to be available in the other map. Indeed each has two indices and the identity has only one; omitting one nonidentity trace yields at most five hits. Apply the same constant Dickson remainder test as in THREE-EXCEPTION-PRIME-SUPPORT.md, using the real cyclotomic polynomial alone. The two orientations k=−5 and −1/5 give no possible characteristic beyond the prime factors of the two recorded resultant gcds. Apart from 2,3,5,7 these are 11,13,29,41,97,223,4691.

If both maps are injective then six indexed hits give at least six common roots of their monic value polynomials P(z)=E₇(z,−5)−L and Q(z)=E₇(z−c,1)−L′ after scaling by a square root of CD. The signs are absorbed into L and L′. Here E is the Dickson polynomial. Therefore P/Q reduces to a ratio of two polynomials of degree at most one. The reversed power series at infinity has coefficients a₀,…,a₆ independent of L,L′, since those enter only in degree seven after reversal. The coefficients are integer polynomials in c. A rational series with numerator and denominator degrees at most one must satisfy a homogeneous linear recurrence of width two at degrees 2 through 6. Hence every 2×2 minor using rows (a_i,a_(i−1)) vanishes in the residue field.

The replay computes the polynomial minors exactly by finite differences with their degree bounds. The gcd of their constant values is 2²·3²·7². For nonzero c, remove their initial powers of c and express them in c² using their parity. The gcd of all integer pairwise resultants of these polynomials is 2²·3·7⁹. Neither case allows any actual characteristic p≥7 with order divisible by seven. Thus two injective maps produce at most five hits on this 7×7 grid.

## Actual exceptional rows

It remains to check the exact finite list of possible high-hit fields. Compute the true Fibonacci state period, discard those whose period is prime to seven, and enumerate every coset of order seven accessible with even ordinary and squared indices and every forbidden residue. Some listed characteristics are regular and were already accounted for in establishing the lower bound. The only genuinely exceptional characteristics that can have more than five hits are p=223 (true period 448, maximum six) and p=281 (true period 56, maximum eight). The further nonregular characteristic 4691 has true period 938 and maximum four. These computations allow all even indices and so also apply when the parity conditions reduce the set of phases.

If at least one of the three exceptional orders involves seven, first choose regular survivors outside the seven-primary coordinate and avoid the at most two exceptions omitting seven, as guaranteed by AT-LEAST-THREE-EXCEPTIONAL.md. Their shift conditions are unaffected by varying seven-primary coordinates on that phase. The remaining exceptional primes are distinct, and therefore hit at most (8+6+5)/49 of this coordinate. This is strictly smaller than its regular survival, contradicting full coverage. No seven-primary exceptional period is possible in the triple.

## Replay

Run node three-exception-seven.mjs with two-exceptions-seven.json, three-exception-centered-traces.json, three-exception-seven-prime-686.json and three-exception-seven-prime-2058.json in the same directory. The complete trace is three-exception-seven.json. The result rules out an entire class of modular obstructions, while the universal prime-representation assertion for individual inputs remains open.
