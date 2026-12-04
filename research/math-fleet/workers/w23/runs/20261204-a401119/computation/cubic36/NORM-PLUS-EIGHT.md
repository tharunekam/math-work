# The cubic exponent 2^m+9 has differential uniformity at least eight for every m≥7

This is an ordinary mathematical proof. The use of the Hasse bound below has not been certified in Lean.

Put K=GF(q), L=GF(q²) and q=2^m. Write N(x)=x^(q+1) and Tr(x)=x+x^q for the relative norm and trace. The cubic monomial is f(x)=N(x)x^8. On a relative-trace slice Tr(x)=T its derivative is

    D(x)=f(x+1)+f(x)=(T+1)x^8+N(x)+T+1.

For h∈K, N(x+h)=N(x)+Th+h². Hence D(x+h)=D(x) exactly when

    A_T(h)=(T+1)h^8+h²+Th=0.

This is a binary linear equation with solutions 0 and 1 for every T. Every trace slice is nonempty. Write u=h²+h, so h^8+h=u+u²+u^4. If u≠0, the equation becomes (T+1)S(u)=1, with S(u)=1+u+u³. Every u of absolute trace zero has exactly two preimages h. Thus two distinct, nonzero, absolute-trace-zero elements u,v with S(u)=S(v)≠0 give a kernel with at least six elements, hence at least eight since it is a binary vector space. Pick T=1+1/S(u).

For u≠v the equality S(u)=S(v) is equivalent to the affine conic u²+uv+v²=1. Its smooth projective completion C has q+1 rational points (it has a rational point), at most two of them at infinity. Each of its three rational functions u,v,u+v has exactly two distinct simple poles over the algebraic closure: they are the two distinct infinite points, and none of the three numerators vanishes at either. For each such function g the Artin–Schreier cover y²+y=g is geometrically connected, since a function of the form w²+w cannot have a simple pole. The two simple poles each give a different exponent 2, so Riemann–Hurwitz gives genus one. Above a pole there is one totally ramified point with the same residue field. Consequently the sum of (-1)^tr(g(P)) over the affine rational points is exactly #C_g(K)-#C(K), which is at least -2√q by the Hasse–Weil bound. Expanding the product of the two trace-zero indicators therefore gives at least (q−1−6√q)/4 affine rational pairs with tr(u)=tr(v)=0.

Discard u=0, v=0 or u=v: at most three ordered pairs. Discard S(u)=S(v)=0 with u≠v: the cubic S has at most three roots, so there are at most six more ordered pairs. For q≥128, (q−1−6√q)/4>9. A suitable pair remains, proving δ_L(x↦x^(q+9))≥8. No parity, coprimality or extra restrictions on m≥7 are required. The cutoff cannot be lowered to 6: q=64 gives d=73, the degree-twelve Bracken–Leander exponent of differential uniformity four.

The elliptic-curve point bound is the standard one, with the ordinary (sum over nonzero elements) Kloosterman normalization if the conic is parametrized. See Carlitz, *Kloosterman sums and finite field extensions*, and the characteristic-two Weil-bound proof at https://doi.org/10.1016/S0022-314X(02)00011-2. The argument above does not require explicit Kloosterman values.
