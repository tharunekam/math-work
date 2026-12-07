# Gap two forces nearly linear stationary growth

Consider any sequence of nonconstant positive affine collisions for the registered odd-cardinality problem of @kamijyojapan, with moving terminal orders \(K=2^A\) and \(K+2\), and \(A\to\infty\). Write \(c,b\) for the ordinary and exceptional stationary counts. Then
\[
             b-c\longrightarrow\infty,\qquad
             \liminf\frac{\log\min(b,c)}{\log K}\ge1 .
\]
Equivalently, for each \(\epsilon>0\) there are only finitely many possible \(K\) with \(\min(b,c)\le K^{1-\epsilon}\). The Diophantine step gives finiteness without an explicit last order. Individual collisions outside affine families and rays at fixed \(K\) remain permitted.

In either orientation set \(d=b-c+2\); this is even. The [stationary count ordering](StationaryCountOrdering.md) gives \(d\ge4\) if the smaller side is ordinary, and \(d\ge6\) otherwise. Suppose first that \(d\) is fixed along an infinite subsequence and that the orientation is fixed. The earlier [order localization](StationaryOrderLocalization.md) gives common least stationary exponent \(A-1\). Each reciprocal sum of weights is therefore \(<4/K\). In the notation of [the normalized count comparison](StationaryCountGrowth.md), its ratio \(T\) is
\[
 T=1+O_d(1/(Kc)).
\]
Indeed the normalized moment at order \(r\) lies between \(1\) and \(1/(1-4/[K(r+|S|-1)])\); both stationary counts tend to infinity and differ by a fixed integer. Define the centered polynomial \(P_j(u)=\prod_{i=1}^j(u+i-(j+1)/2)\), with \(P_0=1\). For fixed \(j\) its paired roots give \(P_j(u)=u^j(1+O_j(u^{-2}))\). Write \(m=c+(d+1)/2\); \(2m\) is an odd integer.

## An approximation by algebraic power sums

We use the following direct consequence of Schlickewei's \(p\)-adic Subspace Theorem. Fix \(P\in\overline{\mathbb Q}[X]\cap\mathbb R[X]\) of positive degree \(D\), and \(\eta>0\). Suppose along infinitely many distinct \(X=2^n\) there are integers \(Z\) with \(|Z-P(X)|\ll X^{-\eta}\). Then \(P\in\mathbb Q[X]\) and \(Z=P(X)\) on an infinite subsequence. To prove this, take the primitive integer vector \((Z,X^D,X^{D-1},\ldots,1)\). At infinity use \(Z-P(X)\) and each remaining coordinate as independent linear forms. At 2 use all the coordinate forms. Powers of \(X\) cancel between the two valuations and \(|Z|_2\le1\); the product is \(O(X^{-\eta})\). As the maximum coordinate is \(O(X^D)\), the theorem with equal numbers of forms and coordinates applies. A rational hyperplane contains infinitely many vectors. The coefficient of \(Z\) must be nonzero, since a nonzero rational polynomial cannot vanish at infinitely many distinct \(X\). Thus \(Z=P_0(X)\) there for rational \(P_0\). The difference \(P_0-P\) tends to zero on that subsequence, forcing the two polynomials to be identical. [Evertse, *The p-adic Subspace Theorem*, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf)

## Smaller ordinary terminal

Here the normalized factorial identity is
\[
 T=\frac K2\,\frac{P_d(m)}{P_d(K+m-1)}.
\]
Putting \(\lambda=(K/2)^{1/d}\) first gives \(m=o(K)\), \(m\asymp K/\lambda\). Indeed the centered polynomials are asymptotic to their leading powers, and \(m/(K+m-1)\asymp K^{-1/d}\). Substitution back gives \(m/(K+m-1)=\lambda^{-1}(1+O_d(m^{-2}))\). Inverting this ratio (whose magnitude tends to zero) yields
\[
 m=\frac{K-1}{\lambda-1}+O_d(m^{-1})
   =2\sum_{j=0}^{d-1}\lambda^j+O_d(\lambda^{-1}).
\]
Choose a subsequence with \(A-1=dn+r\) at a fixed \(0\le r<d\). Then \(\lambda=\alpha X\) with \(\alpha=2^{r/d}\) and \(X=2^n\). The odd integer \(Z=2m\) approximates \(4\sum_{j<d}(\alpha X)^j\) with error \(O_d(X^{-1})\). The preceding lemma makes the coefficient \(4\alpha\) rational. Hence \(r=0,\alpha=1\); the polynomial takes values divisible by four, contradicting the odd integer equality.

## Smaller exceptional terminal

Here the exact ratio is
\[
 T=2K\,\frac{P_{d-4}(K+m-1)}{P_d(m)} .
\]
The stationary size satisfies \(m\asymp K^{1-3/d}=o(K)\): if \(m\ge K\), the comparable leading powers imply \(m^4=O_d(K)\), a contradiction; with \(m<K\) the claimed size then follows. Write \(w=m/K\) and \(z=2^{1/d}K^{-3/d}\). Let \(u(z)\) be the analytic solution near zero to \(u=z(1+u)^{1-4/d}\) with \(u(0)=0\). Replacing the centered polynomials by their leading powers and \(K+m-1\) by \(K+m\) gives
\[
 w/(1+w)^{1-4/d}=z(1+O_d(m^{-2}+K^{-1})).
\]
The function on the left has derivative one at zero; its local inverse has bounded derivative. Thus \(m=K u(z)+O_d(m^{-1}+m/K)\). Lagrange inversion gives
\[
 [z^j]u(z)=a_j=\frac1j\binom{j(1-4/d)}{j-1}.
\]
Choose a subsequence \(A=dn+r\), \(0\le r<d\) fixed, and \(X=2^n\). Truncate at \(J=\lfloor d/3\rfloor\). The omitted term \(Kz^{J+1}\) is \(O_d(X^{-1})\), and both previously estimated errors are \(O_d(X^{-3})\). Therefore the odd integer \(Z=2m\) differs by \(O_d(X^{-1})\) from the algebraic polynomial \(2K\sum_{j=1}^J a_j z^j\) in \(X\). Its powers are \(d-3j\) and its leading degree \(d-3\) is positive.

If \(3\mid d\), the constant is \(2^{1+1/3}a_{d/3}\), irrational: \(a_j=\binom{j-4/3}{j-1}/j\) at this index is positive and rational. This contradicts the polynomial approximation lemma. If \(3\nmid d\), the constant is zero. The lemma forces a rational polynomial equal to odd \(Z\) on infinitely many powers \(X\). Every positive-power term of a fixed rational polynomial has positive dyadic valuation there for all large \(n\). Their sum cannot be an odd integer.

Thus no fixed \(d\) can recur at infinitely many terminal orders. Both orientations consequently have \(d\to\infty\). For the smaller ordinary side the earlier factorial inequality gives \(K^{d-1}<8e^2N^d\), and for the smaller exceptional side it gives \(K^{d-3}<2e^2N^d\), where \(N\) is at most an absolute constant times each stationary size plus an absolute additive constant. Taking logarithms proves the growth assertion.

[Exact centered and inverse-series checks](verify-gap-two-growth.py) · [Recorded coefficients](gap-two-growth-check.json)
