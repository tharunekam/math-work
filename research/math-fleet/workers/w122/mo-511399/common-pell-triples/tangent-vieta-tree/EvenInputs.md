# Every positive even degree is excluded

Let \(u\) run through positive integers congruent to 3 modulo 4. There is no polynomial \(X\in\mathbb Q[u]\) of positive even degree which is positive and integral at infinitely many such parameters and makes
\[
 (1+X)(1+(u+1)X)(1+u^2X)
\]
a square at those parameters.

The [earlier degree bound and cubic classification](TangentTree.md) therefore reduce every possible additional recurring rational input function to an odd degree in
\[
 5,\ 7,\ 9,\ 11,\ 13,\ 15,\ 17,\ 19,\ 21,\ 23,\ 25.
\]
The two established affine functions are \((u-3)/4\) and \(u-2\). This proof also supplies an elementary verification of the degree-four exclusion in [QuarticInputs.md](QuarticInputs.md).

## The two positive patterns

Put \(A=1+X\), \(B=1+(u+1)X\), \(C=1+u^2X\), and \(\phi=u^2-u-1\). Let \(d\ge2\) be even and let \(k>0\) be the leading coefficient of \(X\). The product has odd degree \(3d+3\). Siegel's theorem, as used in the earlier paper, forces its squarefree part to be a rational linear factor. Write its root as \(r\).

The pairwise identities give the same twelve squarefree parity patterns as in the quartic proof,
\[
\begin{aligned}
 A/k&=u^\epsilon(u-1)^\alpha(u+1)^\beta
 (u-r)^{[j=A]}P^2,\\
 B/k&=u^\epsilon\phi^\gamma (u-r)^{[j=B]}Q^2,\\
 C/k&=(u-1)^\alpha(u+1)^\beta\phi^\gamma
 (u-r)^{[j=C]}R^2,
\end{aligned}
\]
where the four exponents are zero or one, \(j\) chooses one of the three factors, and \(P,Q,R\) are monic. Coincident residual roots remain covered by these expressions.

If \(j=A\) or \(j=C\), parity gives \(\epsilon=1\). Since \(\phi(-1)=1\), the second equation would give \(B(-1)\le0\), contradicting \(B(-1)=1\). Hence \(j=B\) and \(\epsilon=0\). Degree parity then gives \(\alpha=\beta\). From \(C(0)=1\) and \(k>0\), one gets \(\gamma=\alpha\). Set \(h=1/k>0\).

## The pattern with \(\alpha=\gamma=0\)

Here \(A/k=P^2\) and \(C/k=R^2\), with degrees \(d/2\) and \(d/2+1\). The exact identity \(C-u^2A=1-u^2\) becomes
\[
 (R-uP)(R+uP)=h(1-u^2).
\]
The second factor has degree \(d/2+1\), so \(d\le2\). For \(d=2\), the first factor is a nonzero constant \(t\). Comparing coefficients gives \(t=-2\), \(h=4\), \(P=u\), \(R=u^2-2\). Thus \(X=u^2/4-1\). But then
\[
 B=\frac{u(u^2+u-4)}4
\]
has three distinct zeros, whereas this pattern requires its squarefree part to be linear. This case is impossible.

## The pattern with \(\alpha=\gamma=1\)

Canceling \(u^2-1\) from the same exact identity now gives
\[
 (uP)^2-\phi R^2=h.
\]
Set \(t=(2u-1)/\sqrt5\), \(F=(uP)/\sqrt h\), and
\(G=\sqrt5 R/(2\sqrt h)\). Then
\[
 F(t)^2-(t^2-1)G(t)^2=1.
\]
The polynomial solutions have \(F=\pm T_n(t)\), where \(T_n\) is the Chebyshev polynomial and \(n=d/2\ge1\). To see the classification directly, substitute
\[
 t=\frac{z+z^{-1}}2,\qquad
 \sqrt{t^2-1}=\frac{z-z^{-1}}2.
\]
The two conjugate factors are inverse units in \(\mathbb C[z,z^{-1}]\). Such units are scalar monomials. Their product and conjugation force the scalar to be \(1\) or \(-1\), so their half-sum is \(\pm T_n(t)\).

The factor \(u\) in \(uP\) now forces
\(T_n(-1/\sqrt5)=0\). This never occurs. Indeed
\[
 V_n=5^{n/2}T_n(-1/\sqrt5)
\]
is the integer sequence
\[
 V_0=1,\quad V_1=-1,\quad
 V_{n+1}=-2V_n-5V_{n-1}.
\]
For every \(n\ge1\), it satisfies
\(V_n\equiv-(-2)^{n-1}\pmod5\), which is nonzero. This finishes the proof for every positive even degree.

The accompanying verifier checks the normalized identities, the exceptional quadratic, and the four-state nonzero cycle of the Pell recurrence modulo 5. Run `python verify-even-inputs.py`.
