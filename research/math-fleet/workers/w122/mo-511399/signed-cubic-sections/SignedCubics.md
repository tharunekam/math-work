# Cubics through four marked points on two polynomial families

For every integer k≥2 in Christopher Sadowski’s four-input polynomial family and every integer k≥3 in Alen Andrašek’s four-input polynomial family, consider the four prescribed positive abscissas together with zero. Select any four of these five and either sign of each ordinate. The unique polynomial q of degree at most three interpolating those four signed points gives no additional positive integral abscissa on the same elliptic curve. In Sadowski’s family there is exactly one specialized signed choice, up to reversing all signs, with any rational residual intersection. It occurs at k=2 and gives abscissas 0 and 85/3. These statements concern the cubic interpolation construction.

The two families and the four original marks are given in [Dujella’s question](https://mathoverflow.net/questions/511399). Their polynomial coefficients, abscissas and ordinates are recorded in family-sadowski.json and family-andrasek.json. The arithmetic checker verifies the five original square identities and that the abscissas stay distinct throughout the stated ranges.

## Residual intersections

Writing F(x)=(1+ax)(1+bx)(1+cx), divide q(x)²−F(x) by the product of the four known linear factors x−xᵢ. Clearing the rational parameter coefficients gives a primitive residual polynomial A(k)x²+B(k)x+C(k), possibly of smaller degree. Changing all four signs leaves the residual fixed. Thus each family has five choices of omitted point and eight sign choices. The independent checker reconstructs all eighty residual identities using Lagrange interpolation, integer polynomials and exact multiplication.

In Sadowski’s family each discriminant, up to a rational square, has an even-degree integer polynomial f(k) with positive square leading coefficient. The square root at infinity gives a polynomial Q/L and a remainder R=L²f−Q² of degree less than deg Q. The certificate proves 0<|R|<2Q−1 beyond a parameter cutoff by checking Taylor coefficients at that cutoff. This places L²f strictly between consecutive squares on the indicated side of Q². The largest cutoff is 16106660. Independent residue sieves and integer square tests cover all smaller parameters, together with specializations where a discriminant or leading coefficient vanishes. The outcome is the single k=2 case above.

Thirty of the Andrašek choices also admit this rational-intersection argument, with no rational residual abscissas on the specified domain. To decide integer intersections for all forty, take a common polynomial divisor g of A and B. An integer root forces g(k) to divide C(k). Explicit integer polynomial identities Ug+VC=N then force g(k) to divide the fixed nonzero integer N. Factoring N and finding the integer roots of every g(k)±d for positive divisors d gives a finite list. This handles 34 choices without a residual integral point. Five other residuals factor entirely on the original abscissas, including their multiplicities. The final residual is a nonzero constant. A separate check of this same divisor argument also covers 39 Sadowski cases.

One of the Andrašek cases with nonsquare leading discriminant illustrates why both arguments help. Here g(k)=k⁴−4k²+2 divides 8 at an integral intersection. The only possible integral parameters are −2, −1, 0, 1 and 2. All lie outside the family’s k≥3 range. The exact Bézout identities and full lists of candidates for the other cases are in divisor-andrasek.json.

## Finite search on other curves

On 3340 concrete curves, an independent search interpolated through every signed choice of four, five or six known points whenever available. It examined 135040 cubics, 54880 quartics and 576 quintics, checking every integral root of the residual polynomial at arbitrary height. It found no new positive abscissas. The starting curves comprise 3326 previously catalogued split cubics and fourteen higher five-input specializations. This calculation is separate from the two all-parameter classifications.

The two independent mathematical replays use SymPy and python-flint. Run the following in this directory.

    python check_sections.py sadowski
    python check_sections.py andrasek

The search for six inputs on a general triple remains open.
