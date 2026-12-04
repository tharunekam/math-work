# Exact removal of every full degree's worth of decimal shift

Suppose the denominator-three input index \(P(10^k)/3\) gives a genuine plateau identity with integral output index polynomial \(S\). Write \(d=\deg P>0\), \(a=[X^d]P\), and \(a_0\in\{0,\ldots,9\}\) for the input units digit in the stable decimal construction. Fix an integer \(h\ge0\). If \(10^{dh}\mid a\), then
\[
  10^{ih}\mid [X^i]P,\qquad 10^{ih}\mid [X^i]S\qquad(i\ge0).
\]
Consequently an unshifted normalized leading slope in \(\{1,2,4\}/3\), multiplied by \(10^j\), requires only \(j\bmod d\) as its leading-shift case. A solution of higher shift descends to an integral primitive representative by substituting \(X/10^h\) for \(X\). Its eventual decimal instances are the same numbers as those of the original polynomial after translating the exponent.

The [signed coefficient identities](../pell/inverse-output-construction.md), with \(R=2P+3\), read
\[
 E=-a_0-\frac{P(P+3)}2+\frac{a^2}{2}X^{2d},\qquad B=5S(S+1).
\]
The signed and unsigned words have that relation coefficientwise, including the terminal group at index zero. In particular, the pair of coefficients vanishes simultaneously. For each nonzero pair \(E_i,B_i\) put \(t_i=\min(v_2(E_i),v_5(E_i))\). The first nonzero decimal digits of the signed and unsigned words agree up to sign modulo ten. It follows that the minimum for \(B_i\) also equals \(t_i\), and that the subset of \(\{2,5\}\) attaining the minimum is the same for the two words. The sign of \(E_i\) makes no difference to this assertion.

Write primes on polynomials for the substitution \(X\mapsto X/10^h\). For a rational polynomial \(A\), let \(v_p(A)=\min_i v_p(A_i)\), with \(v_p(0)=+\infty\). Multiplication of the \(i\)-th coefficients by \(10^{-ih}\) leaves the attaining-prime sets unchanged and changes their common minimum to \(t_i-ih\). Taking the least over all indices, and the union of the attaining-prime sets there, gives
\[
 \min_{p\in\{2,5\}}v_p(E')=\min_{p\in\{2,5\}}v_p(B'),
 \qquad \operatorname{argmin}_p v_p(E')=\operatorname{argmin}_p v_p(B').
\]
These coefficient valuations are multiplicative in the additive-valuation convention: \(v_p(UV)=v_p(U)+v_p(V)\). Clearing powers of \(p\) and reducing modulo \(p\) proves this by the lack of zero divisors in \(\mathbb F_p[X]\).

Set \(\alpha_p=v_p(P')\), \(\beta_p=v_p(S')\). Since the rescaled leading coefficient \(a/10^{dh}\) is integral by hypothesis, at a prime with \(\alpha_p<0\) the term \(P'(P'+3)/2\) has strictly smaller valuation than either correction to \(E'\). Hence
\[
 v_p(E')=2\alpha_p-v_p(2)\quad(\alpha_p<0),\qquad
 v_p(E')\ge -v_p(2)\quad(\alpha_p\ge0).
\]
If any \(\alpha_p\) were negative, the global minimum for \(E'\) would be negative and attained at a prime with \(\alpha_p<0\). Indeed a negative \(\alpha_p\) is at most \(-1\), giving at most \(-2\) above, whereas every other displayed lower bound is at least \(-1\). At such an attaining prime \(v_p(B')=v_p(E')<0\), which forces \(\beta_p<0\) and \(v_p(B')=2\beta_p+v_p(5)\). At two this value is even and \(2\alpha_p-v_p(2)\) is odd. At five it is odd and \(2\alpha_p-v_p(2)\) is even. This contradiction shows \(P'\) is integral at both primes.

We now have \(v_2(E')\ge-1\) and \(v_5(E')\ge0\). If \(\beta_2<0\), then \(v_2(B')\le-2\), below the global minimum allowed by \(E'\). If \(\beta_5<0\) after \(\beta_2\ge0\), then the minimum for \(B'\) would be negative and attained at five, which is impossible for \(E'\). Thus \(S'\) too is integral at both primes. Powers of two and five are the only possible denominators introduced by the substitution, so \(P',S'\in\mathbb Z[X]\), as claimed.

This compares the finitely many coefficients of an exact polynomial identity. It neither asserts that any primitive family exists nor bounds the sizes of its remaining primitive coefficients. This is ordinary mathematics and has no Lean receipt.
