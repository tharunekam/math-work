# All positive integral input charts in the rational isogeny class 21840f

There are exactly two primitive positive coefficient triples in the entire rational isogeny class 21840f with a positive integral input.

| Coefficients | All positive inputs | Respective square roots |
|---|---|---|
| \(1,5,26\) | \(1,4,24,97,17480760\) | \(18,105,1375,10962,833320674911\) |
| \(3,16,128\) | \(33\) | \(14950\) |

For arbitrary coefficients, multiply a primitive triple by any positive divisor of one of its inputs and divide that input by the same divisor. This recovers every quadruple. The five inputs on the first triple were previously known. The result here classifies every rational origin and scale on the entire group.

## Curve and coordinates

The four Cremona models 21840f1 through 21840f4 have rational torsion groups of orders \(2,4,2,2\). Only 21840f2 has full rational two-torsion, necessary for three positive distinct slopes. Its minimal equation is \(y^2=x^3-x^2-4480x+104272\). Its certified generators are \((54,130),(14,210)\) and torsion generators \((28,0),(49,0)\). Translating to \(Z=x+76\) gives
\[
 y^2=Z(Z-104)(Z-125).
\]
The source files are the 20000–29999 allgens, allisog and intpts files at Cremona's pinned commit. [Cremona generators](https://github.com/JohnCremona/ecdata/blob/6fedd3ab463a70e52061ebc0b04832ad19fd2e01/allgens/allgens.20000-29999) · [Isogeny matrix](https://github.com/JohnCremona/ecdata/blob/6fedd3ab463a70e52061ebc0b04832ad19fd2e01/allisog/allisog.20000-29999) · [Database reliability](https://www.lmfdb.org/knowledge/show/rcs.rigor.ec.q)

An isomorphism preserving infinity is affine on the abscissa. Moving the origin of a genus-one curve first gives such a pointed isomorphism by translation. The leading cubic coefficient of the original model and the canonical monic model are positive. Comparing leading terms with the square of the ordinate multiplier forces the affine scale positive. Consequently an admissible chart has its input zero at \(u>125\), with its three ratios in the fixed increasing order of the roots \(0,104,125\). Changing which branch point goes to infinity is also covered by translating by a rational point of order two. The group enumeration includes all four torsion cosets and both signs of the free coefficients modulo simultaneous negation.

For a marked rational coordinate \(Z=N/D\) in lowest terms, the [common-origin denominator inequalities](../cremona-origins/CremonaOriginCensus.md) give
\[
 N>250D,\quad 2625D^2<104N,\quad \log N<2\log Z .
\]
Indeed, \(k=Z/u\) and \(j=(Z-104)/(u-104)>k\) are integers. The positive integer \(N-104Dk\) divides \(104k(k-1)\), because it is coprime to \(D\). It exceeds \(21Dk\). Combining these bounds with \(125Dk<N\) proves the second inequality.

## Exact height control

Put \(M=\max(|m_1|,|m_2|)\) for a marked point \(P=m_1G_1+m_2G_2+T\). Its abscissa is non-torsion, since all finite torsion coordinates are roots. Write \(h_Z=\log\max(|N|,D)\) and \(\widehat h(P)=\tfrac12\lim4^{-j}h_Z(2^jP)\). The duplication numerators are
\[
 F=N^4-26000N^2D^2+13000^2D^4,\quad G=4ND(N^2-229ND+13000D^2).
\]
Each has coefficient sum below \(10^9\), so \(h_Z(2P)-4h_Z(P)<21\). For the reverse bound, their homogeneous resultant \(R_0\) is nonzero because the three cubic roots are distinct. The degree-seven Sylvester matrix gives both Bézout identities for \(R_0N^7,R_0D^7\), multiplying each quartic by cubics. All eight coefficients in either identity are cofactors of magnitude at most \(7!(10^9)^7\). Since \((N,D)=1\), \(\gcd(F,G)\mid R_0\). Applying the identity for the larger coordinate, dividing by that gcd and cancelling \(R_0\) bounds the lower height loss by \(\log(8\cdot7!(10^9)^7)<157\).

Six doublings starting at the abscissas \(130,90,13\) of \(G_1,G_2,G_1+G_2\) give projective heights before the logarithm of bit lengths 4313, 6229, 14271. Telescoping bounds each canonical height between the respective endpoints
\[
 (0.357,0.367),\quad(0.519,0.529),\quad(1.199,1.210).
\]
The verifier uses \(0.6931<\log 2<0.6932\) and an error in \([-157,21]/(6\cdot4^6)\). The off-diagonal entry in the height pairing is positive and smaller than \(0.168\). Diagonal dominance gives
\[
 M^2/6<\widehat h(P)<h_Z(P)/2+3.5<\log Z+3.5.
\]

## Initial bound from real elliptic logarithms

Write \(\ell(P)=R_F(Z,Z-104,Z-125)\) for the absolute identity-component logarithm with differential \(dZ/(2y)\), and \(\omega\) for its real period. Thus \(\ell(P)\le1/\sqrt{Z-125}<\sqrt{2/Z}\). Work with the logarithms of \(2G_1,2G_2\); both doubles belong to the identity component. In Stroeker and Tzanakis's convention the differential is \(dZ/y\), and their real period is \(2\omega\). After choosing consistent signs, \(4\ell(P)\) up to sign is a nonzero linear form in that full period and two logarithms of the doubled generators. Its two integer coefficients have magnitudes \(|m_i|\), and its period coefficient has magnitude at most \(2M+1\). This is ordinary addition modulo the real period, doubling the relation to remove the torsion.

For the short equation the coefficients are \(a=-13441/3\), \(b=104272-4480/3-2/27\). The rational \(j\)-invariant is \(9713030100484/1164515625\). Thus \(h_E=\max(1,h(a/4,b/16),h(j))<60\). The real and imaginary periods are rectangular. The ratio of the real to the imaginary period magnitude is at most \(\sqrt{125/21}<3\) by the arithmetic-geometric mean bounds from the three roots. After choosing a period basis in the usual fundamental domain, the area \(|\omega_1|^2\operatorname{Im}\tau\) is unchanged. All three chosen real logarithms have magnitude at most the real period. The term \(3\pi |u_i|^2/(|\omega_1|^2\operatorname{Im}\tau)\) is therefore below \(9\pi\). The canonical heights of the doubles are below 3. In the explicit appendix theorem take \(r=2,\ A_0=A_1=A_2=100,\ \mathcal E=e,\ t=1\). Its constant \(c_4\) is below \(10^{100}\). [Stroeker and Tzanakis, appendix, pp. 16–18](https://users.math.uoc.gr/~tzanakis/Papers/Acta94-v2.pdf)

Suppose \(M\ge10^{150}\). The parameter \(B=3M\) dominates \(e^{100}\) and all integer coefficients. David's estimate and the upper integral bound imply
\[
 M^2/12<10^{100}(\log(3M)+1)(\log\log(3M)+61)^4+4.
\]
On that range the two factors are respectively less than \(2\log M\) and \(\log M\); also \(\log M<M^{1/10}\). The resulting bound \(M^2<36\cdot10^{100}M^{1/2}\) is impossible. Hence \(M<10^{150}\).

## Certified reduction and all origins

The [integer Carlson and lattice verifier](../sadowski-special-fibers/archimedean_tools.mjs) encloses the two ratios \(\theta_i=\ell(2G_i)/\omega\) to over 500 decimal places and proves \(\omega>2/5\). Its input is the monic chart \(W=Z-130\), with coordinates \((0,130),(-40,210)\). All bounds are rounded outwards. For each \((C,H)=(10^{465},10^{150}),(10^{11},100)\), the weights \(\lfloor C\theta_i\rfloor\) agree at both interval endpoints. The recorded integral change of basis is unimodular. All three exact Gram–Schmidt squared lengths, tested by leading Gram determinants, exceed \(11H^2\). Otherwise a nonzero form with \(|m_i|\le H\) and \(|k+\sum m_i\theta_i|<H/C\) would give a vector of squared length below \(2H^2+(3H)^2\). Since \(2\ell(P)/\omega\) is such a linear form up to sign, this gives
\[
 Z\le125+\left(2C/(\omega H)\right)^2 < 125+25(C/H)^2 .
\]
The first pass and the height inequalities give \(M<100\). The second gives \(M<18\).

The exact group enumeration takes the entire square \(|m_i|\le18\), quotienting by simultaneous negation and retaining all four torsion translates. It obtains 2,739 finite abscissas and eleven passing the two necessary bounds. For every one, test **every** integer \(2\le k<Z/125\), giving 18,180,276 positions. For \(u=Z/k\) both \((Z-104)/(u-104)\) and \((Z-125)/(u-125)\) must be integral. Seven positions pass. Six have square product of the three integer ratios. For each surviving triple \(k,j,l\), the primitive coefficients are \((k-1,j-1,l-1)/g\) at input \(g=\gcd(k-1,j-1,l-1)\). The two origins are \(130\) and \(128\), respectively. Explicit evaluation on the original cubic verifies every displayed root; thus the requisite square normalization is attained. The complete eleven coordinates, lattice certificates and two reconstructed models are in the adjoining receipt.

~~~sh
node verify-all-origins-21840f.mjs
~~~
