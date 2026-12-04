# A scale gap for any fixed list of paired-square inputs

Let t_i be m≥3 distinct positive integers and 0<b<c be integers. Suppose every y_i=√((1+bt_i)(1+ct_i)) is an integer, taking positive signs. Put z_i=1/t_i, W_i=1/[t_i ∏_{j≠i}(z_i−z_j)] and let g be their positive rational gcd. Then c>64g² b^(2m−3), without a height cutoff.

Indeed f(z)=√((b+z)(c+z)) has f(z_i)=y_i/t_i. Its order k=m−1 divided difference ΣW_i y_i is a multiple of g and equals f^(k)(ξ)/k! for some ξ>0. Now f″(z)=−(c−b)²(b+z)^(−3/2)(c+z)^(−3/2)/4. All Leibniz terms in each further derivative have the same alternating sign, so the divided difference is nonzero. At ℓ=k−2 additional derivatives, the unsigned sum of coefficients is (3)_ℓ=k!/2, by the product rule and the identity (1+z)^(−3/2)(1+z)^(−3/2)=(1+z)^(−3). Bound each extra denominator below by b and (c−b)² strictly above by c². The strict upper bound for its absolute value is √c/(8b^(m−3/2)). Combining it with the lower bound g yields the result.

For each six-subset of {1,5,7,26,145,3432,3480}, the exact rational g, listed in order of the omitted element, is 34110960/1823357671826760327503, 568516/64338528156246049327419, 1421290/6534669463710026876321, 601315/7622234685741647399862, 235248/6566411191323132364621, 54665/221631336123458184, 53911/5943001600312197624. The resulting exponent is nine.
