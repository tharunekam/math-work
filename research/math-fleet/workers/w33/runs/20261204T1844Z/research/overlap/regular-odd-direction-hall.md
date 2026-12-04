# Regular positive odd-face signings have a unique optimal set in every direction

Let a signing of Q_n assign +1 to retained edges and -1 to missing
edges. Assume every coordinate face has sign product -1 and the retained
graph is d-regular, with positive signed degree

\[
\lambda=2d-n>0.
\]

Then `lambda^2=n`. In every coordinate direction, the current retained
edges are the **unique maximum-cardinality** legal full-direction choice
when all transverse edges are fixed. For n>1 the following stronger
expansion holds. If C is the set of currently missing direction sites,
P the retained sites, and L the graph of sites whose transverse edge is
retained in both facets, then for every `U subseteq C`,

\[
\boxed{\quad |N_L(U)|\ge
 \frac{\lambda+1}{\lambda-1}|U|.\quad}
\tag{1}
\]

This is an ordinary finite theorem, not a Lean certificate. It concerns
full-direction replacements; a separate note treats the unresolved
general single-star question.

## 1. The exact Clifford compression

The signed adjacency S is symmetric and satisfies `S^2=nI`: diagonal
terms count n backtracks and the two paths across every face cancel.
Regularity gives `S1=lambda 1`, so `lambda^2=n`.

Fix a direction and split Q_n into its two Q_(n-1) facets. Write A,C_1
for their signed adjacencies, t for the vector of vertical signs, and
T=diag(t). In this vertex order,

\[
S=\begin{pmatrix}A&T\\T&C_1\end{pmatrix}.
\]

Odd mixed-face products give, entry by entry,

\[
C_1=-TAT.
\tag{2}
\]

Each horizontal facet is itself odd-signed, hence
`A^2=(n-1)I` and `||A||=sqrt(n-1)`. The constant eigenvector equations
in the two facets are

\[
A1=\lambda1-t,\qquad C_1 1=\lambda1-t.
\]

Using (2) in the second equation yields

\[
At=1-\lambda t.
\tag{3}
\]

Let P={t=+1}, C={t=-1}; their indicators are `(1+t)/2` and `(1-t)/2`.
Equations (3) and the preceding row equation imply

\[
A1_P=(\lambda+1)1_C,
\qquad
A1_C=(\lambda-1)1_P.
\tag{4}
\]

Set `B=Pi_P A Pi_C`, viewed as a matrix from C to P. Orthogonal
projection cannot increase the operator norm, so

\[
\|B\|\le\sqrt{n-1}.
\tag{5}
\]

This is the required compression; it is not an assumption on an
arbitrarily defined local matrix.

## 2. Identification of the signed crossing matrix

For a transverse edge xy, write a for its sign in facet zero and b for
its sign in facet one. Odd curvature says

```
b = -t(x)t(y)a.
```

If x,y have the same vertical sign, the horizontal signs are opposite,
so their edge belongs to neither L nor the both-missing graph Z.
If their vertical signs differ, the horizontal signs agree: they both
are positive precisely for an L edge and both negative precisely for
a Z edge. Therefore L and Z are bipartite between P and C, and

\[
B=\operatorname{Adj}(L)_{P,C}-\operatorname{Adj}(Z)_{P,C}.
\tag{6}
\]

Equation (4) says each C-row of B-transpose has signed sum lambda+1.

## 3. Expansion and uniqueness

Take a nonempty U subseteq C and put W=N_L(U), a subset of P. The total
signed sum from U to all of P is `(lambda+1)|U|`. Outside W there are
no positive entries, so deleting those nonpositive terms gives

\[
(\lambda+1)|U|
 \le \langle1_W,B1_U\rangle
 \le \sqrt{|W|}\,\|B\|\,\sqrt{|U|}.
\]

Use (5), square, and divide by `(n-1)|U|`. Because
`n-1=(lambda-1)(lambda+1)`, this proves (1).

A legal full-direction choice is an independent set of L. If such a
choice introduces the missing-site subset U, it must omit every site
of W from the old choice P. For U nonempty, (1) gives

\[
|\text{new choice}|
 \le |P|-\frac{2|U|}{\lambda-1}<|P|.
\]

The integer loss is at least `ceil(2|U|/(lambda-1))`. A changed choice
introducing no missing site is a proper subset of P and also loses
edges. This proves uniqueness, without invoking an external Hall or
matching theorem. When n=1, lambda=1 and the graph is its single edge;
uniqueness is immediate and no division by lambda-1 is used.

## 4. Direction means and dimension scope

For the signed flip operator D_i, anticommutation gives
`S D_i + D_i S = 2I`. Taking its quadratic form on the constant vector
shows that the mean sign in every direction is `1/lambda`. Thus each
direction has retained-site proportion `(1+1/lambda)/2`, and

\[
|P|/|C|=(\lambda+1)/(\lambda-1)
\]

when n>1. The expansion bound is therefore an equality for U=C.

The integer signed sum on the `2^(n-1)` direction sites is
`2^(n-1)/lambda`. Since lambda is a positive integer, it must be a
power of two, and n a power of four. The existence/attainment
classification is established in Lujia Wang, *The frustration index
of fully frustrated hypercubes*, arXiv:2611.14906v1, Proposition 5.4;
the paper credits the power-of-four attaining constructions to Brass,
Harborth and Nienborg. Primary manuscript:
https://arxiv.org/abs/2611.14906 ; author-paper PDF mirror read in this
session: https://arxiv.cnoctave.top/pdf/2611.14906 .

This dimension observation is not needed for the compression proof.
No extension from regular odd-face signings to arbitrary square-free
cube graphs is asserted, and the single-star crossing matrix is not
the compression B used above.
