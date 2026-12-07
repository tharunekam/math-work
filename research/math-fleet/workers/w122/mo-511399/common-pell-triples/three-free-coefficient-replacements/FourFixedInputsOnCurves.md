# Four fixed inputs on integral coefficient curves

Fix four distinct positive rational inputs. If they belong to at least three distinct squareclasses in \(\mathbb Q^\times/\mathbb Q^{\times2}\), every fixed algebraic coefficient curve contains only finitely many positive integer models retaining the four inputs. All sixty four-input subsets of the twelve five-input source lists meet this condition. For three distinct prescribed squareclasses, an infinite integral curve would have at least one constant coefficient. This applies to 111 of the 120 three-input subsets. Run \`node verify-four-squareclasses.mjs\` for the two counts.

Even in the remaining four-input case, an infinite integral curve would have three nonconstant coefficient functions and a unique largest pole order. The following arguments refer to a curve in coefficient space and do not require a prescribed parametrization.

## The squareclasses at a pole

Use the square-root lift and normalization of [FiveFixedInputsOnCurves.md](FiveFixedInputsOnCurves.md). Infinitely many positive integer models force a genus-zero curve with one rational infinity or two quadratic-conjugate infinities; the split two-point case is excluded by the bounded-denominator unit argument there. The pole divisors of the rational coefficient functions are ordered. A constant coefficient is positive because the curve has positive integral specializations. At an odd point above any level \(-1/h\), such a coefficient cannot equal the largest varying coefficient. With at most two varying coefficients, four inputs give at least \(2d\) odd points and at most \(d\) zeros of the available difference, where \(d>0\) is the largest degree. Thus all three vary for an infinite four-input family.

Every one of these three functions then has a pole at each infinity. At either pole let \(K\) denote the residue field, of degree at most two over \(\mathbb Q\). For any two retained inputs \(h,k\), the rational function \(Y_h/Y_k\) is a unit there and its residue has square \((h/k)^3\). Dividing by \(h/k\) gives \(\sqrt{h/k}\in K\). The square roots of two independent rational squareclasses generate a biquadratic field. All the retained inputs must consequently lie in at most two rational squareclasses. This part also applies to any three prescribed inputs if all coefficients are nonconstant.

## Equality at four fibers

One infinity would give the sharper lower bound \(2d+2\) against \(2d\) difference zeros. Thus there would be two conjugate infinities. They are real: if both were nonreal, the three real coefficient functions would be bounded on the compact real locus of the projective normalization and yield only finitely many integral triples. Choose a real coordinate \(u\) with the two poles at zero and infinity. Every nonconstant coefficient is a real Laurent polynomial with equal pole orders at the two points, each order positive.

Write \(F_1,F_2,F_3\) for the coefficients, \(P(z)=\prod_j(z+1/h_j)\), and \(D=u\,d/du\). For any coefficient \(F_i\) of largest degree \(d=2m\), exactly \(2d\) points over the four negative levels have odd multiplicity. Indeed that many are required by Riemann–Hurwitz, and the two coefficient differences can account for at most \(2d\). Consequently each difference has exactly \(d\) simple disjoint finite zeros, every zero is such an odd point, all finite ramification of \(F_i\) is over the four levels, and the only local multiplicities in those fibers are 1 and 2. For the last assertion, equality in \(e-\mathbf 1_{e\text{ odd}}\le2(e-1)\) requires \(e=1,2\). As rational functions, for some nonzero real \(c_i\),
\[
 (D F_i)^2(F_i-F_j)(F_i-F_k)=c_iP(F_i).
\]
The two sides have the same finite zero divisors and the same pole divisor at zero and infinity. The zeros of \(D F_i\) give exactly the double preimages.

If \(F_i,F_j\) both have maximum degree, differentiating their two identities at each common zero gives
\[
 D(c_j F_i+c_i F_j)=k_{ij}(F_i-F_j)
\]
for a real constant \(k_{ij}\), possibly zero. At a shared zero \(F_i=F_j=r\), the third coefficient differs from \(r\), and \(D F_i,D F_j,D F_i-D F_j\) are nonzero. Differentiation gives \(D F_i(D F_i-D F_j)(r-F_k)=c_iP'(r)\) and its counterpart with \(i,j\) exchanged. The resulting Laurent numerator vanishes at all \(2m\) simple zeros and has poles bounded by the divisor of poles of \(F_i-F_j\), which proves proportionality.

### Exactly two maximal coefficients

Suppose \(F_1,F_2\) are maximal and the third has smaller degree. Put \(\lambda=\lim_{u\to\infty}F_2/F_1\). Both leading coefficients are nonzero, and full pole order of \(F_1-F_2\) gives \(\lambda\ne1\). Comparing leading terms gives \(c_1=m^2(1-\lambda)\) and \(c_2=m^2(1-1/\lambda)\). The same first identity at zero gives the identical ratio there. In the differential relation the two pole comparisons now yield \(\pm m(c_2+c_1\lambda)=k_{12}(1-\lambda)\). Hence \(c_2+c_1\lambda=0\), and \(\lambda=-1\). An infinite set of distinct positive integral triples approaches one of the two real poles after passage to a subsequence, by compactness and boundedness elsewhere. Near either pole the two maximal functions have opposite signs, which excludes this case.

### Three maximal coefficients

If all three are maximal, apply the pairwise differential equations around the cycle \((1,2),(2,3),(3,1)\). At each Laurent exponent \(n\) its three coefficients form a vector in the kernel of the three corresponding linear equations. Their determinant is cubic in \(n\), with leading coefficient \(2c_1c_2c_3\ne0\). At zero the constant-vector difference matrix is singular, and at \(m,-m\) the nonzero leading and trailing coefficient vectors give singular matrices. These are all roots. Consequently only the modes \(0,m,-m\) occur in any map. In \(w=u^m\) the functions are real degree-two Laurent polynomials with simple poles at both ends. The power map is unramified on the punctured line, so odd finite fiber multiplicities must still pair there.

Each of the three maps branches at two of the four specified levels, and is regular over the other two. At a regular level a map supplies two distinct fiber points. One regular map at a level is impossible because both points require a partner. There are six regular incidences, so their multiplicities across the four levels are either \(2,2,2,0\) or \(3,3,0,0\).

In the first pattern every pair of maps shares an entire degree-two regular fiber, since each map occurs in two such levels. Equal zero and pole divisors at that level imply affine dependence of those two maps. All three maps therefore have the same two critical points. All three take the fourth, common branch value; two take it at the same critical point. Those two maps are affinely related and share full fibers at two distinct values. Their affine relation fixes both, so they coincide, contradicting distinct coefficients.

In the second pattern the maps have the same two distinct real branch values \(R\pm2S\), with \(S>0\). The degree-two Laurent form is then \(R+S(\alpha_i w+\alpha_i^{-1}w^{-1})\) with real nonzero \(\alpha_i\). The \(\alpha_i\) are distinct. At any common regular level the two roots are \(\alpha_i^{-1}z,\alpha_i^{-1}z^{-1}\) for the same \(z\), where \(z^2\ne1\). Their three unordered pairs must form a triangle: every vertex has even incidence, there are no loops, and three edges leave only a triangle. Traversing it shows that a product of three factors from \(z^2,z^{-2}\) equals one. Thus \(z^2\) is a primitive cube root of unity. Any intersection between two different pairs would give a ratio of distinct real \(\alpha_i\)'s equal to \(z^2\) or \(z^{-2}\), which is impossible. This excludes the last equal-degree possibility.

The remaining candidate for an infinite four-input curve has one coefficient of strictly larger pole order than each of the others and its heights occupy at most two rational squareclasses.
