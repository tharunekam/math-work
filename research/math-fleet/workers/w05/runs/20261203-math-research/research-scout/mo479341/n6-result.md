# Stanley’s refined meander determinant at order six

For all 132 noncrossing matchings on twelve labelled points, the refined meander determinant has exactly eight distinct irreducible factors over the rational power-sum ring. With each factor monic in $p_1$, all eight are Schur-positive. The computation below certifies only order six. A four-matching example in the last section shows why the positive-semidefinite coefficient argument alone cannot establish the proposed factor property for every order. [Original question](https://mathoverflow.net/questions/479341) · [Order five and the character-Gram argument](n5-result.md)

## Eight rational determinants

Write $R$ for cyclic rotation of the twelve boundary points and $S$ for the reflection $i\mapsto-i\pmod{12}$. The integer matrices $A_\nu$ recording the relative cycle partition $\nu$ of two matchings commute with both permutations. Consequently the meander matrix $H=\sum_{\nu\vdash6}p_\nu A_\nu$ preserves each rational joint subspace given by the primitive order $d\mid12$ of the rotation eigenvalues and reflection sign $s=\pm1$.

For $d>2$, $R-R^{-1}$ commutes with $H$, interchanges the reflection signs, and is invertible on the primitive-order-$d$ subspace because its rotation eigenvalues have order greater than two. Hence the two reflection signs contribute identical factors. Taking the remaining spaces separately gives the following table. The multiplicities account for the full matrix dimension, since $12+2+2+12+2(12+10+12+18)=132$.

| Primitive order | Reflection sign | Dimension | Multiplicity | Weighted degree of irreducible factor |
|---|---|---:|---:|---:|
| 1 | + | 12 | 1 | 72 |
| 1 | − | 2 | 1 | 12 |
| 2 | + | 2 | 1 | 12 |
| 2 | − | 12 | 1 | 72 |
| 3 | + | 12 | 2 | 72 |
| 4 | + | 10 | 2 | 60 |
| 6 | + | 12 | 2 | 72 |
| 12 | + | 18 | 2 | 108 |

The rank calculation uses the fixed-point projection $F_t=(t/12)\sum_{j=0}^{12/t-1}R^{jt}$ for $t\mid12$. The projection onto primitive order $d$ equals $E_d=\sum_{t\mid d}\mu(d/t)F_t$. Taking the rank of $(1+sS)E_d/2$ gives each dimension in the table. The implementation checks every $A_\nu$ preserves the chosen column bases.

## Why modular specializations decide rational irreducibility

Every diagonal entry of $H$ is $p_1^6$. Every other entry includes fewer than six factors $p_1$. Therefore on any rational invariant subspace of dimension $b$, the determinant $F$ is monic of degree $D=6b$ in $p_1$. It is homogeneous of the same weighted degree for the convention $\deg p_i=i$. Its coefficients in $p_1,\ldots,p_6$ are integers. Indeed every $A_\nu$ preserves the full lattice $W\cap\mathbb Z^{132}$ of the rational subspace $W$, so it has integral matrices in a lattice basis.

If $F$ factored over the rationals, monicity and Gauss’s lemma would give monic factors over $\mathbb Z[p_2,\dots,p_6][p_1]$ with $p_1$-degrees $e$ and $D-e$ for some $1\le e\le D/2$. In particular, a factor of $p_1$-degree zero must divide the leading coefficient one and is a unit. Under any specialization of $p_2,\ldots,p_6$ in a prime field, the two degrees remain exactly the same. Thus $e$ must be a subset sum of the degrees of the specialized irreducible factors, listed with multiplicity. Taking the intersection of the possible degrees across the recorded specializations leaves the empty set for each of the eight blocks. This proves irreducibility. Adjoining the unused power-sum variables preserves irreducibility.

For example, the positive-reflection primitive-order-4 block is monic of degree 60. One specialization gives irreducible degrees $17,43$, so the only remaining possibility is $e=17$. A second gives $1,2,2,6,49$, which has no subset of degree 17. For primitive rotation orders 3 and 12, a single irreducible specialized polynomial of degree 72 and 108 respectively already suffices. All eight factors are distinct. The common specialization modulo 211 at $(p_2,p_3,p_4,p_5,p_6)=(173,96,197,91,78)$ gives different degree multisets for every pair of blocks of the same size. [All 25 specialization certificates](n6-modular-screens.json) · [Computation](n6_modular_screen.py) · [Independent exact verifier](verify_n5_n6.py) · [Verification output](independent-verification.log)

A second implementation enumerated matchings from Dyck words, used their odd-to-even permutations to reconstruct the entries, built rational block matrices by exact row reduction, and evaluated the specialized determinants using a separate finite-field determinant implementation and Lagrange interpolation. It reproduced every listed factor-degree multiset. It also rebuilt the four order-five restricted matrices and confirmed their published specialization coefficients and irreducibility.

For each preserved rational space $W$, the character expansion $H=\sum_{\lambda\vdash6}s_\lambda K_\lambda$ has positive-semidefinite coefficient matrices. Restricting to $W$, taking an orthonormal basis, and applying Cauchy–Binet expresses the determinant as a nonnegative real linear combination of products of Schur functions. The Littlewood–Richardson rule makes its Schur coefficients nonnegative. They are rational because the determinant belongs to the rational power-sum ring. Its coefficient on $p_1^{6b}$ is one in every basis, giving the normalization used in the irreducibility proof. The existing all-order squared-norm argument proves Schur positivity of the sum of the entries as well. The irreducibility calculation at order six furnishes no assertion about the block determinants of arbitrary order.

## Four noncrossing matchings with a mixed-sign factor

Label the ten boundary vertices $1,2,\ldots,10$. A permutation $v\in S_5$ encodes chords from $2a-1$ to $2v(a)$. Use the identity matching and, for $j\in\{3,4,5\}$, the matching encoded by $v_j=(1\ j\ 2)$. For this last matching the three changed chords have endpoints $1\! -\! 2j$, $3\! -\! 2$, and $2j-1\! -\!4$. They are nested or disjoint, and all remaining chords connect adjacent vertices. Thus the four matchings belong to the same complete order-five matrix used in the earlier calculation.

For $j\ne k$, $v_j^{-1}v_k$ is a 3-cycle, as is each $v_j$. The four-by-four principal submatrix has diagonal $A=p_1^5$ and off-diagonal $B=p_1^2p_3$. Its determinant equals $(A-B)^3(A+3B)$. It has the rational irreducible factor
$$
p_1^3+3p_3=4s_{(3)}-s_{(2,1)}+4s_{(1,1,1)}.
$$
Irreducibility follows from linearity in $p_3$ with nonzero constant leading coefficient. Neither sign is Schur-positive. This disproves the proposed generalization to arbitrary group-character Gram principal minors, including principal minors selected from the noncrossing matching basis. To establish the original all-order assertion, any proof using positive-semidefinite coefficients needs more information about the *full* matching family and its factors.
