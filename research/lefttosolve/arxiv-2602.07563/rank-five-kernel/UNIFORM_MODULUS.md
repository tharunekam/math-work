# An explicit rectangle-uniform lower bound

For m,n≥5 real and |u|≤26/25, let V be the normalized rank-five numerator in the five-box certificate. Then

|V(m−5,n−5,u)| / V(m−5,n−5,0) ≥ 294978793185203459 / 42936801910400390625000000 > 1/145558945.

For a patch, let Sₚq be the tensor after the two board coordinate changes at the original spectral value u=0. Each Sₚq is strictly positive, as the exact verifier checks. Let gₚq=c₀−Σ_{j>0}|cⱼ| be the gap in the corresponding transformed and multiplied row. Put D=25(a+b) for the Möbius center a/b and L=Σⱼ|bⱼ| for the multiplier coefficients. On |w|≤1, the modulus of the product of the multiplier and the spectral homogenizing factor is at most L D¹⁰. For the nonnegative board weights Wₚq and positive board denominator K, the row bound therefore gives

K L D¹⁰ |V(M,N,u)| ≥ Σ Wₚq gₚq,  and  K V(M,N,0) = Σ Wₚq Sₚq > 0.

Take the minimum of gₚq/(L D¹⁰ Sₚq) over the 605 rows. The five exact minima occur at row (0,0) within their respective charts. The first, tight-square chart gives the smallest guaranteed ratio. These are minima of the bounds supplied by the integer witnesses, not a claim of sharpness for |V| itself.

Run `python quantitative_bound.py` to reproduce all five rational values in `QUANTITATIVE_BOUND.json`. The same ratio applies to the ordinary numerator P(m,n,mnu/5)/P(m,n,0), since the normalizing factor is positive and independent of u.
