# Exact congruence acceleration for the sextic parameter search

Use the notation of the [signed sextic construction](sextic-signed-construction.md). For fixed \(b=b_4>0\) and \(W=B_4/5\), put \(c=-b_2>0\). The required equations are \(b_1=cb_3/b\) and \(W=y_0b+2cb_3^2/b+c^2\). Nonnegativity of groups two and three implies
\[
 2c^2/b\le y_0\le c b_3^2/b^2.
\]
Substitution yields \(7c^2\le W\) and \(b(W-c^2)/(3c)\le b_3^2\le b(W-3c^2)/(2c)\). Intersect this with \(b_3^2\ge2cb\) from group six and \(b_3^2\le b(W-c^2-b)/(2c)\) from \(y_0\ge1\).

Set \(g=\gcd(c,b)\), \(b_3=(b/g)z\), \(b_1=(c/g)z\). Positive odd integral \(y_0\) requires
\[
 2(c/g)(b/g) z^2\equiv W-c^2-b\pmod{2b}.
\]
First filter \(c\bmod 2b\) using divisibility of the right side by \(2b/g\). This is necessary because both the coefficient and modulus are multiples of \(2b/g\). Then divide the linear coefficient of \(z^2\) and the modulus by their gcd, invert the remaining coefficient, and enumerate the resulting square-root residue classes through the exact range for \(z^2\). Reconstruct \(y_0\). The resulting tuples are exactly those that passed all middle nonnegative-coefficient tests of the original enumerator. Both directions follow from the same displayed equations.

The standalone deterministic check compared both complete tuple sets for 2,488 parameter pairs, including 700 selected with a fixed pseudorandom seed. It matched all 11,246 tuples, including multiplicities. The archival 1–200 range uses the earlier enumerator; this acceleration is a separate implementation for future larger coefficients. [Parameter generator](sextic_parameters_fast.py) · [Complete exact checker](sextic_fast.py) · [Comparison program](sextic_parameter_check.py) · [Receipt](sextic-parameter-check.json)
