# A pointwise divisor estimate for the two prime supports

Blomer, Brüdern and Dietmann, Theorem 4, prove an asymptotic for two free squares and two squares with largest prime factor \(\le n^{\theta/2}\), for each fixed \(\theta>0\) and \(4\nmid n\). Their Section 3.1 uses Jacobi's binary-norm divisor convolution, splitting at \(\sqrt n(\log n)^{-100}\). Lemmas 2.1–2.3 require smoothness cutoff \(Y\ge X^\delta\) for fixed \(\delta>0\). Their \(O(n(\log n)^{-1/30})\) error is already larger than the polylogarithmic scale considered below. Substituting the fixed cutoff 5 leaves the hypotheses. The count of positive 5-smooth integers up to \(X\) grows as a constant times \((\log X)^3\), whereas extrapolating \(X\rho(\log X/\log5)\) to this range gives a quantity tending to zero. The original two different prime supports would also need to be imposed. [Blomer, Brüdern and Dietmann, *Sums of smooth squares*](https://doi.org/10.1112/S0010437X09004254)

## A sufficient estimate covering every primitive class

Let \(X\le n<2X\), \(4\nmid n\), \(r=n\bmod8\). Take a rectangle \(1\le b\le B,\ 1\le j\le D\), with \(9^B,25^D\le X^\eta/32\) and both \(B,D\asymp\log X\), for one fixed \(0<\eta<1/2\). Use all shapes
\[
\mathcal F_r=\{(u,v)\in\{1,4,16\}^2:r-u-v\equiv1,2,5\bmod8\}.
\]
These sets are nonempty: \((4,4)\) works for \(r=1,2,5\), \((1,1)\) for \(r=3,7\), and \((4,1)\) for \(r=6\). The shapes use admissible dyadic exponents \(0,1,2\). This restriction gives a sufficient family, without assuming that every possible representation occurs in it.

For each shape put \(s=u9^b+v25^j\). Here \(s\le X^\eta\), and \(\lambda=2\) if \(r-u-v\equiv2\bmod8\), otherwise \(\lambda=1\). The number \(M=(n-s)/\lambda\) is odd and \(1\bmod4\). Any square \(M\) immediately supplies a representation, so suppose all \(M\) are nonsquares. Define
\[
A_\ell(t)=\sum_{b=1}^{B} e^{2\pi i t9^b/\ell},\quad
B_\ell(t)=\sum_{j=1}^{D} e^{2\pi i t25^j/\ell},\quad
L_\chi(T)=\sum_{m\le T}\frac{\chi_4(m)}m,\quad
Q_\lambda=\left\lfloor\sqrt{n/\lambda}\right\rfloor .
\]
Write \(e_\ell(z)=e^{2\pi iz/\ell}\). The following real bilinear sum contains no free two-square variables:
\[
\mathcal E(n)=\sum_{(u,v)\in\mathcal F_r}\ 
\sum_{2\le\ell\le Q_\lambda}
\frac{\chi_4(\ell)}{\ell}L_\chi(Q_\lambda/\ell)
\sum_{\substack{h\bmod\ell\\(h,\ell)=1}}
 e_\ell(-hn) A_\ell(hu)B_\ell(hv).
\]
Uniformly for the above inputs one has
\[
\frac18\sum_{u,v,b,j}r_2(M)
 = \frac\pi4\,|\mathcal F_r|BD+\mathcal E(n)+O(1).
\]
Indeed Jacobi's formula and complementary divisor pairing give \(r_2(M)/8=\sum_{d<\sqrt M,d\mid M}\chi_4(d)\). Replace the upper bound by \(d\le Q_\lambda\). The variation of \(\sqrt M\) over the entire offset range is \(O(X^{\eta-1/2})<1\). At most one integer \(d\) can be added per shape, and \(d\asymp\sqrt X>X^\eta\). Even \(d\) have zero coefficient. For odd \(d\), the congruence \(d\mid M\) fixes at most one numerical \(s\) among all \(s\le X^\eta\), with bounded multiplicity as shown below. This proves the uniform \(O(1)\) cutoff error. For odd \(d\) use \(d\mid M\iff d\mid n-s\), apply additive character orthogonality, and reduce each frequency modulo \(d\) to lowest denominator \(\ell\). Writing \(d=m\ell\) gives the displayed weight. The denominator-one term equals \(BD L_\chi(Q_\lambda)=BD(\pi/4+O(X^{-1/2}))\) per shape by the alternating arctangent series.

A concrete sufficient lower estimate, stronger than positivity, would therefore be
\[
\mathcal E(n)\ \ge\
-\frac\pi4|\mathcal F_r|BD+\frac{BD}{\sqrt{\log X}}
\]
for all sufficiently large primitive \(n\) in the nonsquare branch. With an effective threshold and finite bridge, plus the accepted reduction by four, this would give the full theorem. This estimate has not been proved.

## What independence proves about the Fourier factors

Across any fixed finite family of the above shapes, only finitely many equalities
\[
u9^b+v25^j=u'9^{b'}+v'25^{j'}
\]
hold with distinct parameter quadruples and positive odd-base exponents. All four terms are units in \(\mathbb Z[1/30]\). A vanishing proper two-term subsum could only pair left with right. Equalities between the two base types are impossible by their 3- and 5-adic valuations. Equality within a base type forces equal dyadic coefficient and equal exponent, and then the other pair is also identical. Thus a nontrivial equality gives a nondegenerate four-term relation. Divide by \(u'9^{b'}\) and apply the nondegenerate unit-equation theorem to the resulting three-term equation. There are finitely many normalized triples. For each fixed pair of shapes the ratio \(v25^j/(u'9^{b'})\) recovers \(j,b'\) from its valuations, and the remaining two coordinates recover \(b,j'\). This proves finiteness and uniform bounded multiplicity. [Evertse, Schlickewei and Schmidt, Theorem 1.1](https://arxiv.org/abs/math/0409604)

In particular, for every individual shape and every \(\ell>X^\eta\), exact orthogonality gives
\[
\sum_{h\bmod\ell}|A_\ell(hu)B_\ell(hv)|^2
  =\ell\,(BD+O(1)).
\]
Above that modulus, congruent offset values are actually equal, so the off-diagonal contribution is bounded independently of \(X,\ell\). This is a pointwise-in-modulus consequence of the multiplicative independence. An absolute-value application of Cauchy–Schwarz to the \(h\)-sum still costs \(O(\sqrt{BD})\) per modulus after its factor \(1/\ell\). Even those large moduli alone number on the order of \(\sqrt X\), apart from the harmless parity restriction. Thus this estimate does not deliver the signed cancellation in \(\mathcal E(n)\). The remaining obstacle is to use the simultaneous phases \(e_\ell(-hn)\) and \(\chi_4(\ell)\) without losing the polylogarithmic target scale.
