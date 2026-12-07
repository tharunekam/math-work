# A support-gap obstruction for plateau output identities

This is an ordinary polynomial obstruction. It does not exclude integer squares obtained only at one fixed decimal base while the support changes.

## A coefficient lemma

Let \(S\in\mathbb R[X]\) be nonconstant with \(S(0)\ge0\), and suppose every coefficient of \(B=S^2+S\) is nonnegative. Put \(m=\deg S\), let \(s\) be the smallest positive exponent in the support of \(B\), and suppose \(s<m\). Let \(2m-g\) be the second-largest exponent in the support of \(B\), where \(g>0\). If
\[
                         3g+s>m,
\]
then the coefficient of \(X^{m+s}\) in \(B\) is strictly positive.

First, \(S(x)\ge0\) for every \(x\ge0\). Otherwise continuity, starting from \(S(0)\ge0\), would force a value in \((-1,0)\), where \(S(x)(S(x)+1)<0\), although \(B(x)\ge0\). Consequently its leading coefficient \(S_m\) is positive. The lowest nonconstant coefficient of \(S\) is at exponent \(s\), because at the first such exponent \(j\), the coefficient of \(B\) is \((2S_0+1)S_j\). Thus \(S_s>0\).

Descending comparison of square coefficients above degree \(2m-g\) gives
\[
 S_i=0\quad(m-g<i<m).
\]
At each degree the only not-yet-zero contribution is \(2S_mS_i\). All products of two non-top coefficients now have degree at most \(2m-2g\). Therefore
\[
 S_i=\frac{B_{m+i}}{2S_m}\ge0
 \quad\text{for positive }i\text{ with }m-2g<i\le m-g.
\]
There is no linear contribution from \(S\) at degree \(m+i>m\).

In the coefficient at degree \(m+s\), the top/lowest pair contributes \(2S_mS_s>0\). Consider any other product \(S_iS_j\) with \(i+j=m+s\). If one index, say \(i\), is at most \(m-2g\), then
\[
              j\ge 2g+s>m-g.
\]
That factor is zero in the gap, or is outside the degree range; the case \(j=m\) is precisely the top/lowest pair already counted. Otherwise both indices are above \(m-2g\), and their coefficients are nonnegative or zero by the preceding comparisons. Thus no other term can cancel the positive pair. The linear term \(S_{m+s}\) is zero. This proves the lemma.

## Application to dyadic input support

Consider a strict denominator-three plateau identity from the [signed-group construction](../pell/inverse-output-construction.md). Let the centered input polynomial \(R\) have nonzero constant term and support contained in
\[
                 \{0,1,2,4,\ldots,2^k\},\qquad k\ge3,
\]
with nonzero coefficients at \(1,2^{k-1},2^k\). Put \(d=2^k\). The terminal can be oriented positive; for an integral numerator its centered constant is odd and hence nonzero. The input weights may have either sign.

The established coefficient description supplies a rational output-index polynomial \(S\), which can be oriented so \(S(0)\ge0\), and a nonnegative coefficient polynomial \(5(S^2+S)\). For each positive exponent below \(2d\), its coefficient vanishes exactly when the corresponding coefficient of \(R^2\) vanishes. This is equality of the zero sets of the signed and unsigned decimal groups. It is not an equality of their magnitudes. [Coefficient integrality](../fresh-positive/polynomial-coefficient-filters.md)

The highest degree below \(2d\) in \(R^2\) is \(3d/2\), with nonzero coefficient \(2r_dr_{d/2}\). Every other degree is at most \(5d/4\). Hence \(m=\deg S=3d/4\), and the gap \(g\) from the largest to second-largest output degree satisfies \(g\ge d/4\). At exponent one, \(R^2\) has coefficient \(2r_0r_1\ne0\), so the smallest positive output exponent is \(s=1\). We have \(s<m\) and
\[
                       3g+s\ge 3d/4+1>m.
\]
The lemma requires a positive coefficient at \(m+1=3d/4+1\).

But \(3d/4+1=2^{k-1}+2^{k-2}+1\) has three distinct nonzero binary digits when \(k\ge3\). A sum of two members of \(\{0,1,2,4,\ldots,2^k\}\), with repetition allowed, has at most two nonzero binary digits. Thus \(R^2\) has zero coefficient at this exponent, a contradiction.

This excludes every such polynomial identity, including arbitrary nonzero signed weights and the degree-eight endpoint \(k=3\). If all dyadic positions are present, it applies in particular. At \(k=2\), the proposed missing exponent is \(m+1=4\), which is in the input-square support, so this proof does not decide the quartic class.

Adding an input exponent \(d/4+1\) can supply the formerly missing square coefficient and alter the output gap. For \(d=8\), the support \(\{0,1,2,3,4,8\}\) fills every input-square degree from zero through twelve. This explains a possible repair; it does not assert an identity for that support. No Lean run or official checker acceptance is claimed, and the original A087597 infinitude question remains open.
