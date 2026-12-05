# A uniformly protected squared-Fibonacci index modulo 4q

Let q be an odd prime with q>13824. Suppose p is a prime divisor of F_q and p>192q. For every prescribed c in F_p and t₀ modulo 4, there is a t modulo 4q reducing to t₀ modulo 4 for which

    F_s + F_t² ≠ c (mod p) for all s modulo 4q.

Take a splitting field of X²−X−1, put w²=5, α=(1+w)/2, and β=−α^(-1). The roots are distinct because p≥7. Since p divides F_q, α^q=β^q=−α^(−q). Therefore α^(2q)=−1 and its order is either 4 or 4q. Order 4 would give α²=−1 and α=−2, forcing p=5 by the characteristic polynomial. Thus the order is 4q. Both Fibonacci functions in the displayed congruence are periodic modulo 4q.

Fix the parity of s separately. On that parity s modulo 4q runs over a coset of μ_(2q) through X=α^s, with no repetition. On the specified residue t modulo 4 there are exactly q indices modulo 4q and Y=α^(2t) gives a coset of μ_q bijectively: the step α^8 has order q. With ε_s=(−1)^s and ε_t=(−1)^t, Binet's formula gives the Laurent equation

    Y+Y^(-1)+wX−w ε_s X^(-1)−(5c+2ε_t)=0.

Rescaling the two coordinate cosets gives a Laurent equation with four nonzero coefficients a,b,d,e and product ratio ab/(de)=−5ε_s, independently of the phases. This differs from one for p≥7. Normalize the Y coefficients by a constant and a square root over the algebraic closure to take the form Y+Y^(-1)+AX+BX^(-1)−C, where AB≠1. (This auxiliary normalization is for the irreducibility argument only and need not preserve the enumerated cosets.) Multiplication by Y gives a monic quadratic with constant term one over K[X±1]. Reducibility over K(X) would, by integrality and unique factorization, give two Laurent-unit roots λX^j and λ^(-1)X^(−j). Matching the two X exponents forces j=±1, and matching the two coefficients forces AB=1. Thus the torus curve is absolutely irreducible for every offset C. A monomial relation X^rY^s=γ on the curve would put it in a translate of an algebraic subtorus. Removing the common divisor of the exponents over an algebraically closed field decomposes that monomial equation into primitive binomials, including multiplicities when p divides the gcd. Its irreducible curve cannot be any such binomial component because its irreducible Laurent polynomial has four distinct nonconstant monomials. This argument includes offsets for which the affine model is singular.

The closure in P¹×P¹ has bidegree (2,2), hence geometric genus at most one. Its boundary consists exactly of the four corners, each smooth: reversing either coordinate in local coordinates yields a nonzero linear term in each coordinate from the two relevant coefficients. The two functions X,Y each have simple zeros or poles at the corners and degree two. For the smooth normalization, χ=2g−2+|S|≤4, where S is the union of those zeros and poles. In particular X^(2q) and Y^q have nonzero differentials as p does not divide 2q. Distinct torus hits remain bounded by the number of points above them if an affine singularity has more than one branch.

Corvaja and Zannier, J. Eur. Math. Soc. 15 (2013), pp. 1927–1942, Theorem 2 and Corollary 2 on p. 1930, bound the number of points on a bidegree-(d1,d2) non-subtorus curve in μ_(m1)×μ_(m2) by the maximum of 3(2m1m2d1d2χ)^(1/3) and 12m1m2d1d2/p. With m1=2q,m2=q,d1=d2=2, the number for the chosen s parity is at most max(12q^(2/3),96q²/p). Summing the two s parities gives at most max(24q^(2/3),192q²/p)<q. Thus fewer than q possible t indices are hit by any s, which proves the existence assertion. The argument allows every c∈F_p.

Source: https://doi.org/10.4171/JEMS/409 (published PDF https://ems.press/content/serial-article-files/31918).
