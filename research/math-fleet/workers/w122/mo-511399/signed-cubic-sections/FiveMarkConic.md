# Signed cubics on the entire five-input family

Let t be a positive integer with s²=33t²+46t+17, and put (a,b,c)=(1,12t+7,12t²+19t+8). Take the five positive abscissas in Sadowski’s construction and the abscissa zero. Choose any four distinct abscissas, choose either ordinate at each, and interpolate a polynomial q of degree at most three. No additional positive integer x satisfies q(x)²=(1+ax)(1+bx)(1+cx). This holds for every positive integral parameter of the conic and every input height. The five original inputs are Sadowski’s. The result here exhausts this interpolation construction.

There are 120 choices up to reversing all four signs. The source order is 0, t, (21t+13−3s)/2, 4t+1, (21t+13+3s)/2, and (16t²+20t+5)(144t³+276t²+157t+24), with s positive. For t≥1 the strict inequalities t<(21t+13−3s)/2<4t+1 follow by squaring and using the conic. The larger conjugate exceeds 4t+1 and is less than the last input since s<8t+3. Changing s to −s interchanges the two conjugates.

## Rational parameter and integer bounds

Set m=(s−2)/(t+1)=u/v in lowest terms with v>0. Then

    δ=u²−33v²,     t+1=−4v(u+5v)/δ,     s=2+u(t+1)/v.

Since gcd(δ,v)=1 and δ divides 4v(u+5v), it divides 4(u+5v). Multiplying by u−5v gives δ dividing 32. Also u>0 and δ<0, so δ is one of −1, −2, −4, −8, −16 or −32. In particular 0<m<√33<6 and |m−√33|<7/v².

Every bounded search on these six norm equations enumerates complete unit orbits. Multiplying u+v√33 by 23+4√33 supplies one enumeration. Above v=50, multiplication by the reciprocal gives strictly smaller positive integer coordinates in the v coordinate, since 132/23<u/v<23/4 there. Thus every positive solution descends to a tested seed. The independent enumeration uses the unit 1057+184√33 and a separately verified descent above v=2000.

## The 103 divisor cases

After dividing by the four prescribed linear factors, write the primitive residual as A(m)x²+B(m)x+C(m). For these 103 choices a polynomial g divides A and B over the integers, is coprime to C, and does not vanish at √33. Homogenize all three coefficients to their common maximum degree. An integral x forces the homogeneous value of g at (u,v) to divide the homogeneous value of C.

One integer polynomial Bézout identity for g and C gives a divisor of N₁ times a power of v. A second identity in the reciprocal coordinate gives a divisor of N₂ times a power of u. Coprimality implies the homogeneous value of g divides N=lcm(N₁,N₂). Both identities are supplied in each certificate.

Write the residue of g modulo m²−33 as a+bm, and let H=|a|+6|b|. Its nonzero integer norm gives |g(√33)|≥1/H. Put K=Σ i|gᵢ|6^(i−1) over positive degrees. The derivative bound and the estimate on m give |g(m)|>1/(2H) once v²>14HK. Thus vᵈ|g(m)|>N when also vᵈ>2HN with d=deg g. All remaining Pell parameters were enumerated. Ten pass the divisibility test in total, and none gives an additional positive integer root.

## The ten square-gap cases

For the ten other irreducible discriminants, put g=m²−33. The identity B²−4AC=g^(2r)f removes the even valuation at g. Write d for the maximum coefficient degree less 2r, so deg f≤2d. The value v^(2d)f(u/v) must be an integer square at a rational residual intersection. The leading residue of f is a nonzero square modulo g. Successive polynomial square-root lifts give integers L and polynomials p,R satisfying

    L² f = p² + g^ℓ R,    ℓ=⌊d/2⌋+1,    deg p≤2ℓ−1.

The certificate bounds |p(m)| away from zero by the same derivative and quadratic-norm calculation as above. Suppose the integer square condition holds and write Z for L times its nonnegative square root. Then the absolute distance between Z and |vᵈp(m)| is bounded by U/v^(2ℓ−d), where U is obtained by dividing the absolute bound for |δ|^ℓ|R(m)| by the lower bound for |p(m)|.

If deg p≤d, the approximant vᵈp(m) is an integer. Once the distance is strictly less than one, equality is the only possibility, and rational roots of R are tested separately. If deg p=d+1, then d is even. Modulo v the relation u²=33v²+δ gives u^(d+1)≡δ^(d/2)u. The approximant therefore differs from an integer by c m, with c equal to the leading coefficient of p times δ^(d/2). For c≠0 the distance from c√33 to the nearest integer is at least 1/(12|c|+2), by multiplying by its quadratic conjugate. The certificates make both the shift from c√33 to cm and the approximation error smaller than one half of this lower bound. Every smaller parameter, and every possible exceptional root of R, was checked. The two-step Pell enumeration reproduced all 226 parameter tests. There are no rational residual roots in these ten cases.

## The seven factor cases

Five residuals split into known abscissas, including zero with multiplicity two in one choice. Two residuals are nonzero constants. The identities are checked over the rational function field, with primitive polynomial coefficients ensuring that specialization introduces no common zero. The independent program reconstructs all 120 interpolation identities in the bivariate integer polynomial ring and checks every exclusion.

    python check_conic.py

This program uses python-flint. The complete index and outcome are in five-conic-complete.json. The auxiliary Lean lemmas in SectionArithmetic.lean prove the Bézout divisibility implication and the integer square gap. The full family classification uses the separate algebraic and finite arithmetic checks.

[Original question and five-input family](https://mathoverflow.net/questions/511399)
