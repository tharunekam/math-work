# The high-weight inverse-restriction torus slope five

For every odd m≥5 put Q=2^m. The power f(x)=x^(2Q−3) on GF(Q²) has a normalized derivative fiber of size at least six, at an output outside GF(Q). Thus it and the compositional inverses of its Frobenius rotations are excluded from the differentially four-uniform power permutations. For the odd half-degree m=3 the maximum is four.

## A binary rational family

Use the basis 1,ω with ω²+ω+1=0 for GF(Q²) over K=GF(Q). This basis works for every odd m. Write x=A+Tω, y=A+T(ω+1)=x^Q, so x+y=T. Away from x=0,1 and their conjugate poles the derivative of f is

    b = y²/x³+(y+1)²/(x+1)³.

Let z=x²+x, P=T²+T and Z=A²+A+T². Then z=Z+Pω, its conjugate is z+P, and

    b z³ = z² + T² z + T².                                      (1)

To check (1), clearing the original denominators gives y²(z+1)+x³, and y²=x²+T² makes this z²+T²(z+1).

Restrict the output to the line b=r+ω with r in K. Consider A,T,r as independent coordinates over GF(2). Separating (1) into the coefficients of 1 and ω gives two binary polynomial equations of degree at most seven in A,T,r. Take three copies with common r and independent input coordinates A_i,T_i. This gives six binary polynomials of degree at most seven in affine seven-space. In this construction treat GF(2)[ω]/(ω²+ω+1) as a rank-two algebra even over extensions in which it splits. Both (1) and its switched-coordinate conjugate are retained by the two binary equations.

## The generic curve and its constant field

Adjoin ω temporarily and put b=r+ω, c=r+ω+1. For each input the two separated equations imply that z is a common root of

    f_T(Z')=b Z'³+Z'²+T² Z'+T²,
    g_T(Z')=c (Z'+P)³+(Z'+P)²+T²(Z'+P)+T².

Their resultant as polynomials in Z' is a nonzero polynomial in T of degree at most 24. The degree follows from the Sylvester determinant, using degrees at most two and six, respectively, in T. At T=1 one has P=0, and the two cubics differ by Z'³ since b+c=1. They have no common finite root because f_1(0)=1, and their homogenizations have no common root at infinity because b,c cannot both vanish. This also proves finiteness of the affine fibers at every fixed r: T has finitely many values, then z satisfies a nonzero polynomial of degree at most three, and A is determined up to the quadratic A²+A=z+Pω+T². Thus any positive-dimensional affine component is a curve that dominates the r-line.

For a component curve over GF(2) its generic coordinate field lies, after adjoining ω, in the tower that adjoins all roots of the T-resultant, then all roots of the indicated polynomials of degree at most three for all T, then the solutions of the quadratics for A. No finite separable degree of the normal closure of the tower has prime factors larger than 24. Indeed a splitting field of a degree-d polynomial has separable Galois order dividing d!, and taking composita and normal closures one floor at a time preserves the indicated prime restriction. Purely inseparable parts create no new finite-field constants. Equivalently one may first pass to the perfect closure of GF(4)(r), where all polynomials are separable after removing repeated factors, and this base change leaves finite constant extensions unchanged. The initial constant extension GF(4)/GF(2) has degree two. In particular the finite constant field of any such component has degree coprime to 31 over GF(2).

The following point of this triple-input curve is in GF(2^31). Use its binary field polynomial X³¹+X³+1, represented by 2147483657. With low 31 bits equal to A and high 31 bits equal to T, a common output and three input representatives are

    r=1419573589,      packed output=3567057237,
    x₁=188832252863540270,
    x₂=1336918588223485362,
    x₃=1417727873085171786.

All six inputs, obtained by also taking x_i+1, have the stated output by ordinary square-and-multiply. The three T coordinates are 87931869, 622551230, 660180986, all distinct and nonzero.

The triple-input variety is smooth of dimension one at this point. After splitting the quadratic constants use independent coordinates x,y. The map (x,y)↦(b,c) given by the derivative and its switched version has diagonal Jacobian. Its first derivative is ((x²+y)/(x²(x+1)²))² and the other is obtained by switching x and y, since the cross partials differentiate squares. Both diagonal entries are nonzero at the three specified inputs, as checked directly in verify-slope5.py. Clearing the denominators leaves these Jacobian ranks unchanged at the point. Pulling back the output line at each of its three inputs therefore gives six independent equations (use the six input variables for the Jacobian minor). Smoothness follows. One can also note that on these odd half-degree fields x²=y=x^Q implies x∈GF(4), which gives real output and hence cannot occur here.

At the closed point represented by this tuple the local ring is regular of dimension one. A regular local ring is a domain, so precisely one irreducible arithmetic component passes through the point. This local ring is a discrete valuation ring, hence integrally closed. Every function-field constant is integral over the ground field, belongs to the local ring, and embeds into its residue field. The residue field lies in GF(2^31), so the component’s field of constants embeds in GF(2^31). Its constant degree is coprime to 31 by the generic tower, hence is one. Since the ground field is perfect this component is geometrically integral.

## Rational points in all sufficiently large fields

The geometric component has degree δ≤7^6=117649 by affine Bézout applied to an isolated one-dimensional component of the six equations. The generic finiteness argument rules out larger affine components, and the original point is smooth. Its projective normalization has genus at most (δ−1)(δ−2)/2, the plane genus bound after a generic birational plane projection over the algebraic closure. For the latter projection, first take a generic affine linear form giving a separating transcendence parameter on the curve. A second generic linear combination of its affine coordinates is a primitive element of the resulting finite separable function field extension. The plane model is birational, and intersections with generic lines show its degree is at most δ. Therefore over GF(Q) the normalization has at least

    Q+1−(δ−1)(δ−2)√Q

rational points. Remove the hyperplane at infinity, the three hyperplanes T_i=0 and the three hyperplanes T_i=T_j. The degree-31 point shows that none contains this component. On its normalization these seven hyperplanes delete at most 7δ points, by pulling back the hyperplane divisors. For m≥69 we have √Q≥2^(69/2)>δ²+8. Thus the point lower bound is greater than 8√Q>7δ. At the endpoint floor(√Q)=24,296,003,999, δ²≤13,841,287,201, 2g≤13,840,934,256 and 7δ≤823,543. Even rounding √Q upward in the negative Hasse–Weil term gives at least 254,016,416,311,192,627,713 normalization points before any deletions.

For odd m each remaining rational point represents three distinct input pairs over GF(Q²). Nonzero T_i rules out the actual-field poles 0,1, and distinct T_i rules out both equality and difference one between two representatives. Thus (1) really is the derivative equation, and all six points have the common non-real output r+ω.

## Finite verification and small exceptions

The separate file slope5-witnesses.csv supplies direct six-input certificates for all primes from 5 through 67 and for m=9,27. The degree-five point is off the line used for the large-field proof; its non-real output is 909 over the field with low-bit modulus 37 and its three representatives are 88,556,792. All other table rows use the specified output line. The independent carryless verifier checks the irreducibility of each binary field polynomial, its three pairs of actual full-field powers, and the nonzero Jacobian and distinct slice coordinates at m=31.

Any odd m<69 divisible by a certified prime p≥5 also inherits a witness from GF(2^(2p)): because m/p is odd, 2^m≡2^p modulo 2^(2p)−1. The remaining m≥5 below 69 are 9 and 27. This proves all odd half-degrees m≥5. A direct census at m=3 checks all 64 inputs and gives maximum four. At m=1 the map has exponent one on GF(4), also of uniformity four.

This is an ordinary proof with a small independently replayable finite part. It addresses one high-weight family which evades the full real-output test. It does not prove the original all-exponent classification.

## Reproduction

Run the independent checker against the shipped CSV.

```sh
python3 verify-slope5.py
```

The search source slope5.py recovers candidates by factoring a degree-fourteen trace polynomial and checks them in the full field. It is optional for validating the recorded certificates. For a prescribed R=r put N=r²+r+1. After removing the t⁴ factor, the resultant used by the search is

    N³(t¹⁴+t¹³)+N²(t¹¹+t¹⁰+t⁷+t⁴)
      +(N³+N)t⁶+(N³+N²)t⁵+(N²+N+1)t³+(N+1)t²+Nt+1.

This short formula can be obtained from the displayed cubics, but the curve proof uses only the elementary degree-24 bound and the direct six-input certificates.


## References for the geometric estimates

* The local irreducible component and the constant-field argument use that a regular local ring is a domain and that a field algebraically closed in its extension gives geometric irreducibility. Over a perfect field the function field is also geometrically reduced. [Stacks Project, Lemma 10.106.2](https://stacks.math.columbia.edu/tag/00NP) and [Lemma 10.47.8](https://stacks.math.columbia.edu/tag/037P).
* For the affine Bézout estimate with reducible intersections, see A. Bernasconi, E. W. Mayr, M. Mnuk and M. Raab, *Computing the Dimension of a Polynomial Ideal*, Theorem 2 and Proposition 1. Their degree is the sum of the degrees of all geometric irreducible components. [Paper, Section 2](https://citeseerx.ist.psu.edu/document?doi=f3015ae0cbf3e6fbc22f9bdb9c10639a8a02055f&repid=rep1&type=pdf).
* For the plane genus bound, see M. Fried and M. Jarden, *Field Arithmetic*, third edition, Chapter 5, Proposition 5.3.4. For the Hasse–Weil bound on the normalization, see H. Stichtenoth, *Algebraic Function Fields and Codes*, second edition, Section 5.2. [Plane curves and genus](https://doi.org/10.1007/978-3-540-77270-5) and [algebraic function fields](https://doi.org/10.1007/978-3-540-76878-4).
