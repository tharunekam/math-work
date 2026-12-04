# Two positive exponents reduce to a cubic in the common monomial

Let \(P(X)=aX^v+bX^u+c\in\mathbb Z[X]\), with \(a>0\), \(b\ne0\) and \(v>u>0\). Assume that \(P(10^k)/3\) is an integer on the exponent subsequence of interest and that infinitely many corresponding triangular inputs have triangular decimal differences. Assume the stable output polynomial \(Q\) for this family has degree \(v+u<2v\); this is the nonterminating leading plateau under study. The W07 stable-block construction gives \(100Q\in\mathbb Z_{\ge0}[X]\) with integral constant. The square lemma yields \(1+8Q=S^2\) for some rational polynomial \(S\) with \(S(0)>0\). Thus \(\deg S=(v+u)/2<v\); if \(v+u\) is odd, the hypotheses already conflict. [W07 multiscale proof](https://github.com/tharunekam/math-work/blob/783255999afc09868a0e687579502875fe27ae01/research/math-fleet/workers/w07/runs/20261203T0739Z-a087597-594793f51e18/review/multiscale-proof.md) · [Sparse-square lemma](sparse-exponents.md)

For completeness, the decimal support translation is as follows. For large \(k\), put \(X=10^k\), and write \(C_i=[X^i](100Q)\). The nonzero decimal digits of each \(C_i\) give a group of differences at the corresponding positions translated by \(ik-2\), with separated groups. The two artificial low places for \(i=0\) are zero since \(C_0\) is divisible by 100. Let \(E_i\) be the signed-digit value of this group, using sign upper digit minus lower digit of the input. A nonzero \(C_i\) gives nonzero \(E_i\): at the smallest nonzero digit, its signed coefficient is not divisible by 10. The input's units digit \(a_0\), leading digit \(h\), sign assignments, and length offset \(c'\) can be made constant on an infinite subsequence. The input length is \(2vk+c'\) because its asymptotic leading coefficient is positive. Telescoping \(9m\) by adjacent input digits gives the identity
\[
 (2P(X)+3)^2=8h10^{c'}X^{2v}+9-8a_0-\tfrac45\sum_i E_iX^i.
\]
Indeed, a digit jump at position \(j\) contributes \(-8(a_{j+1}-a_j)10^{j+1}\) to \(9(8m+1)\). The equality on an infinite subsequence is polynomial equality. For \(0<i<2v\), the supports of \(Q\) and \((2P+3)^2\) therefore agree exactly.

Below exponent \(v\) all nonconstant terms of \((2P+3)^2\) have exponents divisible by \(u\). Taking the formal square root of \(1+8Q\) at zero shows inductively that all coefficients of \(S\) below \(v\) also have exponents divisible by \(u\). Since \(\deg S<v\), the entire polynomial \(S^2\) is in \(\mathbb Q[X^u]\). If \(v\ne2u\), the coefficient of \(X^v\) in \((2P+3)^2\) is \(4a(2c+3)\ne0\), so \(u\mid v\). If \(v=2u\) divisibility already holds.

Replace \(X^u\) by \(Z\) and write \(w=v/u\). The reduced discriminant in \(Z\) has degree \(w+1\) and is itself a polynomial square by the support argument for \(S\), hence \(w\) is odd and \(w\ge3\). For \(w\ge3\), its support is contained in \(\{0,1,2,w,w+1\}\), and all five coefficients are strictly positive. Indeed the three input coefficients at the nonconstant exponents \(1,2,w\) below the top adjacent term are nonzero with no collisions, as is the coefficient at \(w+1\). Write the discriminant as
\[
 f_0+f_1 Z+f_2Z^2+f_w Z^w+f_{w+1}Z^{w+1}.
\]
Set \(G=f_0+f_1Z+f_2Z^2\), and let \(g=\sqrt G\) have positive constant. The square root of the full discriminant agrees with \(g\) through degree \(w-1\), and the former has degree \((w+1)/2\). For \(w\ge7\) this forces two consecutive vanishing coefficients of \(g\) immediately following index \((w+1)/2\). The differential identity \(2Gg'=G'g\) makes every later coefficient vanish: the coefficient determining \(g_{j+1}\) has nonzero multiplier \(2f_0(j+1)\) and only uses the preceding two coefficients. Thus \(g\) would be a polynomial of degree at most one, contradicting the nonzero coefficient of the full square root at \((w+1)/2<w\).

For \(w=5\), the required coefficient \(g_4\) is
\[
 -\frac{(4f_0 f_2-f_1^2)(4f_0 f_2-5f_1^2)}{128 f_0^{7/2}}.
\]
If the first factor vanishes, \(g\) terminates at degree one, again impossible. If the second factor vanishes, then \(g_2=(4f_0 f_2-f_1^2)/(8f_0^{3/2})>0\) and \(g_3=-f_1(4f_0 f_2-f_1^2)/(16f_0^{5/2})<0\). The coefficient of degree five in the square of the full cubic root is \(2g_2g_3<0\), contrary to \(f_5>0\). Therefore \(w=3\). Only inputs \(aZ^3+bZ+c\) remain in this two-positive-exponent plateau class. This is a reduction to the cubic coefficient problem, not a conclusion about the full A087597 sequence.
