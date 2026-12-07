# A ternary Gram constraint on all 109 vector hosts

In any regular 2,187-point translation completion, let \(p_P\in\bigwedge^3\mathbb F_3^7\) be the Plücker coordinate vector of a vector host \(P\). Changing its basis multiplies this vector by \(1\) or \(-1\). The matrix
\[
  G_{I,J}=\sum_{P} p_{P,I}p_{P,J}\quad\text{in }\mathbb F_3
\]
is therefore independent of all 109 choices of host bases. Its indices are the 35 increasing triples of coordinate positions. The incidence restrictions put this symmetric matrix in an explicitly determined **133-dimensional** subspace of the 630-dimensional space of symmetric matrices. Decomposability of the individual host vectors alone restricts it to a 490-dimensional subspace. Consequently the model supplies **357 further independent linear constraints** on these quadratic host coordinates. This conclusion applies to every rooted specimen and every choice of native host orientations in the regular model.

## Complementary solids

Fix a solid \(X=PG(3,3)\) in \(PG(6,3)\). Write \(n_0,n_1,n_2,n_3\) for the host counts with intersections empty, a projective point, a projective line, or a projective plane. There are 40 points in the solid. Nonshort points each have multiplicity one and shorts have multiplicity \(1+3w_s\). Thus
\[
 n_0+n_1+n_2+n_3=109,\qquad n_1+4n_2+13n_3=40+3\sum_{s\in X}w_s.
\]
Subtracting gives \(n_0=3(23+n_2+4n_3-\sum_{s\in X}w_s)\). In particular the number of vector hosts disjoint from **each** solid is a multiple of three. [Original multiplicity formula](../CAP-SECTIONS.md)

A nonzero decomposable three-form \(q=\alpha\wedge\beta\wedge\gamma\) defines the solid whose vector space is the common kernel of the three independent forms. Its pairing with \(p_P\) is nonzero precisely when the corresponding host is disjoint from that solid. Every nonzero ternary element squares to one. It follows that
\[
   \sum_P(q\mathbin{\cdot}p_P)^2=0
\]
for every decomposable three-form. This also gives a small family of self-orthogonal codes: fixing independent \(\alpha,\beta\) and varying \(\gamma\) produces a linear evaluation code of length 109, all of whose weights are divisible by three.

## Separating the coordinate types

Let \(V\) be the span of the coordinate lists \((p_Ip_J)_{I\le J}\) as \(p\) varies through decomposable trivectors. Here 630 counts coordinates, and \(p\) ranges over every generator. Under the natural pairing of such lists, a diagonal term has multiplier one and each off-diagonal term has multiplier two. The host matrix belongs both to \(V\), as a sum of such lists, and to \(V^\perp\), by the solid count.

Group the coordinates \((I,J)\) by the multiplicities \(0,1,2\) of the seven basis indices in the two triples. Each block is a direct summand of \(V\). Indeed diagonal coordinate scalings, including singular scalings, preserve decomposability or give zero. For a single scaling \(t\in\mathbb F_3\), the functions \(1,t,t^2\) are linearly independent on the three possible scalars. Linear combinations of the scalings therefore project onto each degree \(0,1,2\). Applying the projections in all seven coordinates separates the blocks. They are also orthogonal to one another in the displayed pairing.

| Common indices in the two triples | Number of blocks | Coordinates per block | Span dimension per block | Radical dimension per block |
|---|---:|---:|---:|---:|
| Three | 35 | 1 | 1 | 0 |
| Two | 210 | 1 | 1 | 0 |
| One | 105 | 3 | 2 | 1 |
| Zero | 7 | 10 | 5 | 4 |

The first two block types contain a nonzero coordinate, obtained from a coordinate plane or by replacing one basis vector with the sum of two. Their one-dimensional forms are nondegenerate. Thus every diagonal entry of \(G\), and every entry for two triples agreeing on two indices, vanishes.

For one repeated basis index \(i\) and distinct ordered indices \(a,b,c,d\), use coordinates
\(p_{iab}p_{icd},p_{iac}p_{ibd},p_{iad}p_{ibc}\), with oriented subscripts. Contraction by the \(i\)-th covector gives a decomposable bivector. Its Plücker identity puts the three products in \(x-y+z=0\). Two independent product vectors are obtained from planes spanned by \(e_i\) and the sums of two disjoint pairs among \(e_a,e_b,e_c,e_d\). This plane of products has orthogonal complement spanned by \((1,-1,1)\). The vector itself satisfies the Plücker identity in characteristic three, so the radical is one-dimensional.

## Six distinct positions

Renumber six selected coordinates \(0,\ldots,5\). Index the ten products \(p_Ip_{I^c}\) by the triples containing 0 in lexicographic order. The fifteen quadratic Plücker relations obtained by taking a two-element set \(A\) and its disjoint complementary four-set \(J\) have rank five on these ten products. Explicitly each relation is \(\sum_t(-1)^t p_{A j_t}p_{J\setminus\{j_t\}}=0\), with the signs from sorting the oriented subscripts. This bounds the span by five.

For the reverse bound, take all fifteen perfect matchings of the six indices. For each matching use the plane spanned by the three sums \(e_a+e_b\) across its paired indices. Its minor on a triple is zero unless the triple meets each matching edge once, in which case the minor is the sign of that transversal. Row reduction of the resulting fifteen product vectors yields
\[
 \begin{pmatrix}
1&0&0&1&0&0&2&2&2&1\\
0&1&0&2&0&0&0&1&0&2\\
0&0&1&1&0&0&0&2&2&0\\
0&0&0&0&1&0&2&2&0&1\\
0&0&0&0&0&1&1&1&1&0
 \end{pmatrix}.
\]
The dot Gram matrix of these rows has zero first row and column and a four-by-four block of ones. Its rank is one. Multiplication by two for off-diagonal products preserves the radical. Hence this block contributes exactly four radical dimensions. A concrete extra identity in the chosen coordinate order is
\[
G_{013,245}+G_{014,235}+G_{023,145}+G_{024,135}=0 .
\]
These are the four pivot coefficients after the free first one. Summing the block dimensions gives \(35+210+2\cdot105+5\cdot7=490\) and \(105+4\cdot7=133\).

A separate calculation enumerates all 33,880 three-dimensional subspaces of the ternary six-space in reduced echelon form. It computes the ten products directly from determinants, obtains rank five again, and finds all 81 radical vectors. The second implementation uses the fifteen universal Plücker relations and the fifteen matching planes. Both calculate the rank-one pairing without system-specific host data. [Two independent checks](verify-host-plucker.mjs) · [Lean solid count and complementary-coordinate Gram calculation](TernaryHostGram.lean)
