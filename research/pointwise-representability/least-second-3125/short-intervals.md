# Short intervals with least second restricted root 3,125

Let \(S\) consist of the integers congruent to \(7\bmod 8\) whose least attainable second restricted root in Sun's four-square representation is \(3125\). For every positive integer \(d\), and for all sufficiently large integers \(X\), there is \(n\in S\) with
\[
X<n\le 2X,\qquad (n-X)^{4d}\le X^{d+1}.
\]
In particular, for each fixed \(\varepsilon>0\), every sufficiently large interval \((X,X+X^{1/4+\varepsilon}]\) contains such an integer. If \(u<v\) are consecutive elements of \(S\), then \(v-u\le u^{1/4+\varepsilon}\) once \(u\) exceeds the corresponding threshold. The formal interval result also permits arbitrary endpoints when the open interval between them contains no member of \(S\).

[Family and consecutive-gap theorems](../../../lemmas/SunShortFamily.lean) · [Compiler and kernel receipt](../../../verification/pointwise-representability/dyadic-count/short-family.json)

## Two square-root approximations

Fix the offset \(T=1^2+3125^2\) and coordinate classes \(a,b\bmod G\). Suppose \(G>0\) and \(T+G^2\le X\). Put \(s=\lfloor\sqrt{X-T}\rfloor\). Select \(x\equiv a\bmod G\) with \(x\le s<x+G\). The remaining amount \(D=X-T-x^2\) lies between zero and \(3sG\). For \(t=\lfloor\sqrt D\rfloor\), select \(y\equiv b\bmod G\) with \(t<y\le t+2G\). Then \(n=T+x^2+y^2\) strictly exceeds \(X\). Its excess satisfies
\[
0<n-X=y^2-D\le 4G(t+G),\qquad (t+G)^2\le 8sG.
\]
Since \(s^2\le X\), these inequalities give \((n-X)^4\le 16384G^6X\). The coordinate construction works for arbitrary residue classes.

[Coordinate theorem](../../../lemmas/SunShortWindow.lean) · [Independent replay](../../../verification/pointwise-representability/short-window-coordinate-bound.json)

## Applying the covering congruences

Choose the base-nine cutoff \(E\) and its actual coordinate modulus \(G\) so that \(2X<9^E\) and \(G^{7d}<X\). The finite progression divides \(G\), giving \(G\ge\max(T,16384)\). Hence \(T+G^2\le X\), and raising the coordinate estimate to the \(d\)-th power gives \((n-X)^{4d}\le X^{d+1}\). This also implies \(n\le2X\). The [coordinate-class theorem](../../../lemmas/SunDyadicClasses.lean) therefore applies below \(9^E\) and puts \(n\) in \(S\). For an empty interval \((u,v)\), take \(X=u\). Its witness must satisfy \(v\le n\), giving the consecutive-gap estimate.

The [dyadic counting theorem](../../../lemmas/SunDyadicNearLinear.lean) gives the complementary bound on the number of distinct elements of \(S\) in \((X,2X)\).
