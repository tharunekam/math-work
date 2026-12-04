# Four-site Euclidean tests and an eighteen-vertex color pattern

Consider the question whether every set of $n$ points in the plane with no three collinear determines at least $\lfloor n/2\rfloor$ positive distances. One can impose all the hereditary color-cover inequalities from a smallest counterexample, together with actual Euclidean realizability of the equality pattern on each four vertices, and still admit abstract patterns at $n=18$ with only eight colors. A common choice of distance values is a substantially stronger condition.

## An exact example

Use sites $0,\ldots,17$. The color of the edge $ij$ is the block containing $i+j\bmod 19$, with blocks in the following order.

\[
\{0,6,11\},\ \{1,9,18\},\ \{8,12,15\},\
\{2,7\},\ \{4,13\},\ \{16,17\},\ \{10,14\},\ \{3,5\}.
\]

Every proper subset $T$ sees at least $\lfloor |T|/2\rfloor$ colors. The exact minimum palettes for cardinalities 1 through 18 are

\[
0,1,1,3,4,5,5,6,7,7,8,8,8,8,8,8,8,8.
\]

The exact minimum vertex-cover numbers of a union of $q=1,\ldots,8$ colors, minimized over all choices of those colors, are

\[
8,10,11,13,14,15,15,17.
\]

Consequently the pattern also has the prescribed-edge spanning-tree property in the [color-cover argument](../color_cover_induction/proof.md). Among the 153 unordered bases, 11 have zero equal-distance apices, 85 have one and 57 have two. Removing any two colors leaves minimum degree at least 11 and hence leaves the graph connected. Indeed a fixed site has at most three incident edges of each color.

All $\binom{18}{4}=3060$ four-vertex restrictions have a planar realization in which the four sites are distinct, no three are collinear, and equality of distances holds exactly for edge pairs of the same color. Up to vertex permutations and independent renaming of colors on a given restriction, 18 equality patterns occur. The [exact output](hereditary_four_site.json) supplies one realization and the multiplicity for each pattern. Coordinates are pairs of integer coefficients in $\mathbb Q(\sqrt7)$. The displayed quadratic form is $x^2+hxy+y^2$ with $h=0$ or 1. For $h=1$, the invertible linear map $(x,y)\mapsto(x+y/2,\sqrt3\,y/2)$ identifies the form with ordinary squared Euclidean distance. The [verifier](hereditary_four_site.py) checks distinct norm labels and each nonzero area by exact arithmetic. It enumerates every vertex subset and every four-vertex restriction.

These witnesses choose color magnitudes separately for each restriction. They give no shared order or values across restrictions.

## A joint Gram certificate

Assign the unknown $X_c$ to the squared length of global color $c$. For a four-set with ordered anchor $o$, let $G_{ij}=X_{oi}+X_{oj}-X_{ij}$ for its other three sites, with $X_{ii}=0$. For a planar realization this is twice a Gram matrix of three vectors in the plane, so $\det G=0$.

The $\binom{8+2}{3}=120$ cubic monomials in the eight colors are the columns of a matrix of these determinant coefficients. The [output](hereditary_four_site.json) lists 120 quartets whose coefficient vectors have rank 120 modulo 1009. Integer coefficients and the nonzero minor modulo 1009 imply the same rank over the rationals. Thus simultaneous vanishing of the determinants forces every degree-three monomial, in particular each $X_c^3$, to vanish. This excludes even a nonzero complex assignment of the squared lengths. The exact modular operations in the script have intermediates below $1009^2$ in signed 64-bit integers.

More generally, at $n\ge6$ there is a precise characterization using these joint cubic equations. Require a common set of distinct positive squared color magnitudes, strict triangle inequalities for their square roots on all triples, and vanishing of the Gram determinants on every four-set. Each four-set then embeds in the Euclidean plane since a two-vector principal submatrix is positive definite by the strict triangle inequalities, and its remaining Schur complement is zero. Menger's embedding theorem in the form proved by Bowers and Bowers shows that the resulting finite metric embeds in the plane. The strict triangle inequalities ensure general position in that embedding. The exceptional cardinality for the four-site embedding test in the plane is five. Hence an example passing the joint positive-real test would already give a solution in the counterexample direction. [Bowers and Bowers, Act 2, corollary to Theorem 2](https://www.math.fsu.edu/~aluffi/archive/paper515.pdf)

## A distance-matrix obstruction for ordered sites

Let $x_0,\ldots,x_{L-1}$ be distinct points of $\mathbb R^d$. Suppose that for every $1\le j<i\le L-2$ the following distances agree.

\[
\|x_i-x_j\|=\|x_{i+1}-x_{j-1}\|.
\]

Then $L\le2d+4$. On the indices $1,\ldots,L-2$, define

\[
M_{ij}=\|x_i-x_j\|^2-\|x_{i+1}-x_{j-1}\|^2 .
\]

This matrix is upper triangular with nonzero diagonal entries $-\|x_{i+1}-x_{i-1}\|^2$, and therefore has rank $L-2$. Expanding the two squared distances expresses $M$ as the sum of a row term, a column term and two scalar-product matrices. Their ranks are at most $1,1,d,d$, respectively, proving the bound. In particular consecutive sites $0,\ldots,8$ already rule out a planar realization of this pair-sum example. The count of eight colors and the general-position constraint are unnecessary for this obstruction.

The same proof bounds $m\le2d+2$ for any four lists of points $a_i,b_i,a'_i,b'_i$ in $\mathbb R^d$ when their two $m$-by-$m$ cross-distance matrices agree strictly below the diagonal and differ everywhere on the diagonal. No principle here forces this pattern in the colored graph of an arbitrary smallest counterexample. The unrestricted distinct-distance question remains unresolved.
