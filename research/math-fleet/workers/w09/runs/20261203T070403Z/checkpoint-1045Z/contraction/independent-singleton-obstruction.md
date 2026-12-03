# An infinite excluded-offset obstruction to the reduced derivative comparison

Select the derivative pair a,b, substitute x_i=z+w_i for every other coordinate independently, and set a=b=z. Write L and Z for the normalized positive power-sum block and subtracted block in the divided derivative, with r=2n−2, m=n−2 and masses L_0=r(n−1), Z_0=n(2n−1)/2 at the all-ones point. For the monomial containing one w_i from each of the m other inputs and only z powers otherwise,

    coef(L)=L_0 (2n−3)_(m),
    coef(Z)=Z_0 2^(−m) Σ_{j=0}^m binom(m,j)(2j)^j(2n+2j)^(m−j).

Indeed, the L multiplier at all selected singleton upper inputs is the multinomial mixed first moment of nK_i (m distinct labels). In Z, a subset of size j among the m other complementary factors gives exponents 2j on that subset and 2n+2j off it.

For every n≥128 the second coefficient is strictly greater than the first. The falling factorial's arithmetic-geometric mean bound is ((3n−3)/2)^m ≤ (1.5 n)^m. Take the one summand j=⌊m/2⌋ in Z. Its probability is at least 1/(m+1). Since at least half the entries have the higher exponent, and 2j≥n−3≥.9n, 2n+2j≥2.9n, their geometric mean exceeds 1.6n. The mass ratio Z_0/L_0=n(2n−1)/(2n−2)² exceeds 1/2. Hence coef(Z)/coef(L)>(16/15)^m/[2(n−1)]. This last lower bound exceeds 1 at n=128, since (1+1/15)^15≥2 and 126≥8·15, and increases thereafter because successive terms have ratio (16/15)(n−1)/n>1.

The independent-offset reduced quotient L−Z therefore fails for every n≥128. This is neither the full divided quotient (which contains further positive blocks) nor the actual fully ordered gap substitution. In particular it supplies no counterexample to the original conjecture.
