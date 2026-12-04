# Extended MO 511399 finite search

The squarefree sieve for (1,b,c) was extended through x=10¹⁰ for the first three families. The range and exact logged counts for each appear in extended.json. It recovers the known five points only for Andrašek k=3.

For the Dujella family b=3a+1, c=24a²+12a+1, x=2, 8 and Z=288a²+192a+26 always give squares. At Z the three factors are respectively (2a+1)(12a+1)², 27(2a+1)(4a+1)², and 3(48a²+28a+3)². At x=3 their product is 4(3a+1)²(9a+4)(6a+1). The gcd of the last two factors divides five, while 6a+1 cannot be five times a square modulo three. Thus the product at x=3 is square exactly when those last two factors are individually square.

Scaling the coefficients at the rational parameter a/2 by two yields integers (a,3a+2,12a²+12a+2) for odd a. The three universal witnesses scale to 1,4,36a²+48a+13. At a=1 this recovers (1,5,26), one of the original question’s five-witness examples. Its exact witnesses in the search are 1,4,24,97,17480760.

The general sieve uses the squarefree part d of ax+1. Its odd-order prime factors must divide (b−a)(c−a). For the integer branch those differences are 2a+1 and (3a+1)(8a+1); for the half-integral branch they are 2(a+1) and (3a+2)(4a+1). The exact progression condition is u²≡d⁻¹ modulo a and x=(d u²−1)/a. The arbitrary-precision Pell specialization and general native implementation were checked against their known witnesses. Every tabulated solution was independently checked by Python isqrt. Counts include the universal formula when it lies above the exhaustive x limit.

For six exceptional curves of the integer branch, a rational-point search used the reduced coordinate u/v with |u|≤10⁶ and 1≤v≤10⁴. It found 219 abscissas, including torsion and already-known combinations. Additional generators were selected by squareclasses of X+ab and X+ac on the split model. Exact doubling verified the one additional half-section used at a=2. The final sweep includes both signs of all combinations modulo global negation and four rational 2-torsion translates. It gave four positive witnesses at each of those six parameters. Neither the rational-point box nor the group search claims to exhaust the rational points of a curve.

The canonical question requires six positive arguments. These bounded checks did not establish that result or a disproof. [Source question](https://mathoverflow.net/questions/511399)
