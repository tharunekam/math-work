# Cubic contacts and rational curves on the five-input family

For positive integers t and s with s² = 33t² + 46t + 17, set b = 12t + 7, c = 12t² + 19t + 8 and F(x) = (1+x)(1+bx)(1+cx). The six ordinary marks are zero and the five inputs displayed in FiveMarkConic.md. Their ordinates can take either sign. At each of the three further marks −1, −1/b and −1/c, the ordinate is zero.

* Every polynomial q of degree at most three having four prescribed contacts at these marks gives only the five known positive integer inputs among the solutions of q(x)² = F(x). At an ordinary mark a contact of multiplicity k prescribes the first k Taylor coefficients on the chosen branch. At a zero-ordinate mark the prescription is a single passage through the point. A polynomial graph through a simple root of F already has intersection multiplicity exactly one there. Four distinct ordinary marks give 120 cases in FiveMarkConic.md. The additional 888 choices are certified below.
* A rational function P/Q of numerator and denominator degrees at most d and e passing through d+e+1 distinct signed ordinary marks gives only the same five positive integer inputs on its graph for (d,e) in {(1,1),(2,1),(3,1),(4,1),(2,2),(3,2)}. This accounts for 456 choices up to simultaneous sign reversal. The assertion covers positive inputs of every height.

These results restrict two methods for extending the five-input construction. The existence of six positive inputs for an unrestricted triple of distinct positive coefficients remains open.

| Residual certificate | Cubic contacts | Rational interpolation |
|---|---:|---:|
| Homogeneous divisor | 826 | 420 |
| Polynomial square gap | 34 | 13 |
| Negative discriminant near the limiting parameter | 13 | 5 |
| Integral auxiliary function for two conjugate roots | 4 | 2 |
| Explicit rational branches | 8 | 0 |
| Constant after removing known factors | 3 | 16 |
| Total | 888 | 456 |

## Reconstruction and specialization

Use the parameter m = (s−2)/(t+1) = u/v in lowest terms. The formulae and descent in FiveMarkConic.md give g = m²−33, a nonzero integer δ = u²−33v² dividing 32, and 0 < √33−m < 7/v². All marked abscissas are distinct throughout the positive family. The three coefficients of F are positive and distinct, so F has three simple roots.

For polynomial contacts, expand y² = F to obtain the requested Taylor coefficients and impose the interpolation conditions over the rational function field in m. The primary construction uses cardinal Hermite polynomials. The independent reconstruction uses successive Newton corrections, checks the squared Taylor series, and verifies the full polynomial identity after removing all prescribed linear factors. The section through the marks specializes at every allowed parameter since the interpolation denominators use only distinct-node differences and nonzero ordinary ordinates.

For rational interpolation put z = Dx, where D is the common abscissa denominator. The primary construction interpolates the signed ordinate times Q at the prescribed nodes and sets the coefficients of degrees above d to zero. The independent construction takes the signed maximal minors of the matrix for P(zᵢ) = yᵢQ(zᵢ). Both give the same intersections after division by the prescribed factors. Ten sign choices have a common numerator and denominator zero at a marked point. These still give a valid overestimate of the intersections. At any allowed parameter the primary coefficient vector of Q is primitive over the parameter ring and cannot vanish as a whole. The interpolation data have no poles there. Two specialized candidate pairs obeying the linear equations have cross-product of degree at most d+e, vanishing at d+e+1 distinct nodes, and hence define the same rational map wherever both pairs are defined. The cleared intersection polynomial is nonzero since F has simple roots and cannot be a rational square. A primitive residual coefficient vector has no common parameter zero. Consequently specialization introduces no missing residual solutions, even when degree drops or the interpolation matrix loses rank. A pole or removable base point can give an extra candidate in the cleared equation. Every surviving finite positive candidate is tested directly against F.

## Integral roots

After removing prescribed factors the residual H(m,x) has degree at most two in x. The homogeneous divisor and square-gap proofs are as in FiveMarkConic.md. The independent divisor check computes the two integer resultants in the parameter and its reciprocal, bounds their homogeneous divisors separately, and checks all surviving specializations. The square-gap replay verifies the lifted square identity exactly and factors its remainder to cover every exceptional rational root. For a factored residual, each branch equals a marked abscissa or has nonpositive sign throughout the limiting interval. All smaller parameters are examined.

Six residual quadratics have a pair of roots that must be treated together. Write H = H₀+H₁x+H₂x². With integers h,d>0 chosen from the certificate, put y = gʰx and remove a common power of g to obtain B₀+B₁y+B₂y²=0, with B₂ nonzero at √33. The certificate supplies integer polynomials pⱼ, of degrees at most 2(d−hj), and defines

    E(m,x) = Σ pⱼ(m) xʲ / g(m)^(d−hj).

For integer x, each term multiplied by 32ᵈ is integral by homogenizing pⱼ and using δ ∣ 32. The Lean lemmas in IntegralGrid.lean check the homogeneous power identity, the divisibility of the clearing factor, and the last integer-gap implication.

The primary calculation reduces B₂ᴷΣpⱼyʲ modulo the quadratic. Its linear remainder is g^(d+1)(a+b y), with nonzero eliminant B₂a²−B₁ab+B₀b². Thus B₂ᴷE=g(a+by) on either branch. Bounds for the two roots and for B₂ near √33 make |32ᵈE|<1 beyond a finite denominator, while the eliminant excludes E=0 there.

The independent calculation takes N=gᵈE and uses the three exact resultants of H with N and with 32ᵈN±gᵈ. It also guards the leading coefficient, discriminant, and H(m,1/2). A Bernstein sign test guarantees all guards are nonzero on one interval ending at √33. At one rational point in that interval a Sturm–Tarski calculation proves |32ᵈN|<|gᵈ| on every real residual root above 1/2. Continuity, the resultants and the boundary guard preserve this inequality along all such roots throughout the interval. The first resultant excludes N=0. Integer x≥1 would therefore make 32ᵈE a nonzero integer of absolute value less than one.

The independent check screens 35,207 parameter occurrences for the divisor certificates and checks 1,152 remaining parameter/row pairs across all six methods. It enumerates the norm solutions by descent with the unit 1057+184√33 and checks the integer factorization against the specialized polynomial at each finite case. No new positive square input occurs.

## Reproduction

In this directory run the following with Python and python-flint. The two emitted independent receipts contain the exact row counts and finite checks.

    python hermite_cubics.py
    python hermite_divisors.py
    python hermite_remaining.py
    python rational_interpolation.py
    python rational_classification.py
    python finish_contacts.py
    python verify_interpolants.py
    python check_contacts_and_rational.py
