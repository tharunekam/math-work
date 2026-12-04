# Signed Laplacian PSD and the scale required of a cut proof of star Hall

Let S be the signed adjacency of any fully frustrated Q_n, n>=1, and
put `lambda=sqrt(n)`, `h=S1`, `N=2^n`. Define the actual signed
Laplacian

\[
L=\operatorname{diag}(h)-S=2L_H-L_{Q_n},
\]

where H consists of the positive edges and each ordinary graph
Laplacian is degree minus adjacency. Then

\[
\boxed{\qquad L\succeq0\quad\Longleftrightarrow\quad
h=\lambda\mathbf1.\qquad}
\tag{1}
\]

This equivalence is an ordinary exact consequence of odd curvature.
It does not prove the unresolved general star Hall property.

## Proof of the equivalence

Odd curvature gives `S^2=nI`; S is symmetric and has zero diagonal.
Therefore `lambda I-S>=0` **for every odd signing**, whether or not it
is regular. If `h=lambda 1`, then `L=lambda I-S`, proving the forward
construction of PSD.

Conversely, assume `L>=0` and put `X=I+S/lambda`. The latter is PSD,
and its diagonal is the all-ones vector. The trace of a product of two
PSD matrices is nonnegative: for example,
`tr(LX)=tr(X^(1/2)LX^(1/2))>=0`. Direct expansion gives

\[
0\le\operatorname{tr}(LX)
 =\sum_xh(x)-\frac{\operatorname{tr}(S^2)}{\lambda}
 =\sum_xh(x)-N\lambda.
\]

On the other hand,

\[
\sum_xh(x)^2=\|S1\|^2=nN=N\lambda^2,
\qquad
\sum_xh(x)\le N\lambda
\]

by Cauchy. Equality is forced, and its positive sign implies
`h(x)=lambda` for every vertex. This completes (1).

Thus replacing global regular spectral saturation by the full signed
Laplacian PSD condition preserves exactly the same hypothesis. The
weaker comparison `lambda I-S>=0` alone contains no information about
star Hall beyond odd curvature; the explicit locally regular Q64 star
failure in `regular-odd-star-link-obstructions.md` already satisfies it.

## Why small cut indicators cannot witness a contradiction

Under `h=lambda 1`, a subset W has

\[
1_W^TL1_W
 =\lambda|W|-2\sum_{xy\in E(Q_n[W])}\sigma_{xy}.
\tag{2}
\]

This equals the signed sum over the cut. Its nonnegativity is automatic
whenever `2e(Q_n[W])<=lambda |W|`, irrespective of the signs of the
internal edges. Two useful sufficient conditions follow.

### Cardinality bound

Every nonempty vertex subset of a cube satisfies

\[
e(Q_n[W])\le\frac{|W|\log_2|W|}{2}.
\tag{3}
\]

For completeness, split over one coordinate into parts of sizes
`a>=b`. Induction bounds internal edges by
`(a log_2 a+b log_2 b)/2`, and there are at most b crossing edges.
With `p=b/(a+b)<=1/2`, the desired inequality is
`H_2(p)>=2p`. Binary entropy is concave and has values zero and one
at zero and one half, so this follows from its chord. Take
`0 log_2 0=0`; the base case is immediate.

Consequently, whenever `|W|<=2^lambda`, (2) is nonnegative from size
alone. Such a cut cannot reveal a star Hall obstruction.

### Radius bound

If W lies in a Hamming ball of radius r, orient each internal edge
toward its endpoint farther from the center. That endpoint has at
most r possible predecessors, so `e(Q_n[W])<=r|W|`. Hence every cut
indicator supported in a ball with `r<=lambda/2` also satisfies (2)
without any sign-specific argument.

These bounds do not say that PSD is useless: a nonlocal test or a
carefully chosen non-indicator vector might exploit global equality.
They identify a concrete obstacle to deducing star Hall by exhibiting
a negative cut from only its deficient root neighborhood. A negative
cut in such a contradiction argument would need more than `2^lambda`
vertices and could not be contained in a Hamming ball of radius at
most `lambda/2`.

The globally regular odd-face star question remains unresolved here
for the attainable dimensions n>=64. No Lean formalization or root
Erdős theorem is claimed.
