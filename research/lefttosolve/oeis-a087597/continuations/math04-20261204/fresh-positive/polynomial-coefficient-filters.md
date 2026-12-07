# Coefficient restrictions for a denominator-three construction

Let \(P\in\mathbb Z[X]\) be nonconstant of positive leading coefficient and suppose \(3\mid P(1)\). Write \(e=2\deg P\), \(F=P(P+3)\), and let \(Q\) be the eventual digit-difference polynomial of \(F(10^k)/18\) from [the stable block calculation](../construction/pinned-w07/review/multiscale-proof.md). Assume \(R^2=1+8Q\) for a rational polynomial \(R\). Then

1. Every nonconstant coefficient of \(P\) is even.
2. \(10Q\in\mathbb Z[X]\), \(R\in\mathbb Z[X]\), and \((R-1)/2\in\mathbb Z[X]\).
3. \(5\mid [X^j]F\) for every \(0<j<e\). If the leading coefficient \(a\) of \(P\) is prime to five, then \(P\equiv aX^{\deg P}+1\pmod5\).

**At the digit just below an internal seam.** Use W07's notation \(z=10^k\), \(H_j=\sum_{i\ge j}F_i z^{i-j}\), \(\gamma_j\equiv H_j\bmod18\). If the lower remainder is negative at a terminating boundary, use the decimal expansion from below. For \(0<j<e\), the true input digits at places \(jk-1,jk-2\) are the first and second fractional digits of \(\gamma_j/18\) with that convention. For even \(\gamma_j\), these digits agree since \(\gamma_j/18\) has denominator dividing nine. At the endpoints 0 and 1 the block range forces the all-zero and all-nine cases respectively. For odd \(\gamma_j\), the digits differ by five. Indeed adding \(1/2\) to any one of the purely repeating fractions with denominator nine changes its first fractional digit by five modulo ten and leaves further fractional digits alone. This covers the terminating value \(1/2\) under both expansions, \(0.5000\ldots\) and \(0.4999\ldots\). Thus the edge at place \(jk-2\) has parity \(\gamma_j\equiv F_j\pmod2\). The stable construction groups all other contributions to coefficient \(Q_j\) at offsets at least \(-1\), so
\[
 100Q_j\equiv F_j\pmod2\qquad(0<j<e).
\]
There is no assertion for the highest seam because the edge to an artificial leading zero is omitted.

**Applying the square identity.** W07's construction gives \(100Q\in\mathbb Z[X]\). Gauss's lemma applied to \((5R)^2=25+2(100Q)\) gives \(5R\in\mathbb Z[X]\). Reduction modulo two now gives \(5R\equiv1\); write \(5R=1+2S\) with \(S\) integral. Its square is \(1\bmod4\), so every nonconstant coefficient of \(100Q\) is even. The seam congruences show \(F_j\) even for \(0<j<e\). Both \(F_0\) and \(F(1)\) are even, whence also \(F_e\) is even. The identity \(\bar P(\bar P+1)=0\) in \(\mathbb F_2[X]\) forces \(\bar P\) constant. Now every \(\gamma_j\) is even. The digits at \(jk-2\) are zero throughout the output (or absent at its top). Integrality of \(Q(0)\) then gives \(10Q\in\mathbb Z[X]\). Reducing \((5R)^2=25+20(10Q)\) modulo five gives \(5\mid5R\) coefficientwise. Hence \(R\in\mathbb Z[X]\). From \(5R^2=5+4(10Q)\), reducing modulo two gives \(R\equiv1\pmod2\). This proves that the output index polynomial is integral as well.

**The seam immediately above.** Write \(G=F/2\) and \(r_j=\gamma_j/2\). The \(j\)-th input block has numerical value \((r_{j+1}z+G_j-r_j)/9\). Its units digit \(b\) satisfies \(b\equiv r_j-G_j\pmod{10}\). The next lower block's high digit is \(r_j\in\{0,\ldots,9\}\). Thus the internal seam at place \(jk-1\) contributes \(|b-r_j|\equiv\pm G_j\pmod5\). This seam is the only contribution to \(10Q_j\) whose weight survives modulo five. Since \(5R^2=5+4(10Q)\), we get \(5\mid10Q_j\) and so \(5\mid G_j\) for \(0<j<e\). Suppose \(a\) is a unit mod five. Completing the square over \(\mathbb F_5\) shows that the product
\[
 (2P+3-2aX^{e/2})(2P+3+2aX^{e/2})
\]
is constant. The second factor has positive degree and nonzero leading coefficient, so the first must vanish. Solving gives \(P\equiv aX^{e/2}+1\pmod5\).

For an unshifted leading coefficient among the three W07 possibilities, these conditions leave 2 and 4, force all interior coefficients to be multiples of ten, and require the constant coefficient to be 1 modulo five. They give necessary restrictions and the output index's integral representation. They do not establish or preclude a surviving construction. The argument is ordinary mathematics and has no Lean receipt.
