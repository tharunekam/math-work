# Deforming five-by-five square-additive grids

For five column positions fixed up to affine change, every full five-by-five family over a smooth projective curve over the rationals of genus at most eight has constant normalized rows. A grid with 24 square entries can first deform nontrivially in genus five. We construct such a family through published near-grid 27. Requiring the fifth square on its varying row gives a genus-seventeen curve whose Jacobian has rational rank **at least 65**.

## Fixed column shape

Let \(C\) be a smooth projective geometrically integral curve over \(\mathbb Q\), and put \(K=\mathbb Q(C)\). Suppose \(b_j=u+\lambda c_j\) for \(u,\lambda\in K\), \(\lambda\ne0\), and five distinct rational constants \(c_j\). For five distinct rows \(a_i\), set \(x_i=(a_i+u)/\lambda\). Each sum is \(\lambda(x_i+c_j)\). Call a deformation nonconstant if at least one \(x_i\) varies.

1. If all 25 sums are squares in \(K\) and \(g(C)\le8\), every \(x_i\) is constant.
2. If 24 specified sums are squares and \(g(C)\le8\), all four complete rows have constant \(x_i\). The remaining \(x_i\) can vary only on a genus-five base. Every rational 24-square seed with distinct column positions realizes this threshold.
3. Once a complete row is constant, a moving row satisfying all five squares requires \(g(C)\ge17\).

### The square-root covers

For \(m\) distinct constants let \(X_m\) be the smooth projective curve obtained by adjoining all \(\sqrt{x+c_j}\) to \(\mathbb Q(x)\). The individual simple zeroes give \(m\) independent square classes over the algebraic closure of the constant field. The resulting cover has degree \(2^m\). Each of the \(m\) finite roots and infinity has inertia of order two. At infinity the ratios of the radicands are units with square leading coefficient. Riemann–Hurwitz gives

$$g(X_m)=1+2^{m-2}(m-3).$$

The relative cover \(Y_m\) adjoins \(\sqrt{(x+c_j)/(x+c_1)}\) for \(2\le j\le m\). Its degree is \(2^{m-1}\), with inertia two at the \(m\) finite roots and no ramification at infinity. Thus

$$g(Y_m)=1+2^{m-3}(m-4).$$

In particular \(Y_5\) and \(X_4\) have genus five and \(X_5\) has genus seventeen. A complete moving row gives a nonconstant map \(C\to Y_5\) by the ratios of its square entries. Rational maps of smooth projective curves extend over all points. When \(g(C)\le8\), Riemann–Hurwitz forces this map to have degree one. It is then an isomorphism and \(g(C)=5\).

### The number of distinct moving rows

In projective coordinates \(z_1,\ldots,z_5\), \(Y_5\) is the inverse image of the line \(z_j^2=X+c_j Z\) under coordinatewise squaring. Its equations are the three independent diagonal quadrics \(\sum v_j z_j^2=0\), where \(\sum v_j=\sum c_jv_j=0\). At a point at most one \(z_j\) vanishes. A dependence between the three Jacobian rows would give a relation supported on that one coordinate, so the intersection is smooth. Geometric irreducibility follows from the degree-16 function field computed above. Adjunction gives the canonical bundle \(\mathcal O(1)\); the degree-two space in the complete-intersection ideal is exactly this net of quadrics.

Every rational automorphism acts linearly in the canonical embedding and preserves the net. Its singular quadrics form five distinct lines \(v_j=0\) in the projective plane of the net. Imposing two specified coordinate zeroes leaves a one-dimensional vector space of relations on the other three distinct \(c_j\); this shows the lines do not coincide. At a general point of each such line the quadric has the corresponding coordinate point as its only singular point. Consequently the automorphism permutes the coordinate axes. Its matrix is monomial. After squaring coordinates it acts on the parameter line by a rational Möbius transformation preserving the five branch points.

The stabilizer of five rational points in \(\mathrm{PGL}_2(\mathbb Q)\) has at most two elements. Its orientation-preserving part acts by cyclic shifts on the five points of the real projective circle. A nontrivial shift would have order five, since fixing three points forces a Möbius transformation to be the identity. An element of order five would have a primitive fifth-root eigenvalue ratio \(\zeta\), so \(\operatorname{tr}(M)^2/\det(M)=2+\zeta+\zeta^{-1}\) would be irrational. The orientation-reversing coset therefore has at most one element.

Once a map \(C\to Y_5\) is an isomorphism, comparison with any other complete moving row gives such an automorphism. There are at most two distinct resulting normalized row functions. Four distinct complete rows therefore include a constant row. For that row choose \(j\) with \(x_i+c_j\ne0\). Its square entry implies \(\lambda=d h^2\) for some \(d\in\mathbb Q^\times,\ h\in K^\times\). Each complete moving row would now give a map to a constant twist of \(X_5\), impossible for \(g(C)\le8\). A row with four specified squares would give a map to a constant twist of \(X_4\); if it moves, the base must again have genus five.

### A family attaining genus five

Take the four good columns of the defective row in any rational 24-square seed. On their curve \(X_4\), hold all five columns and the four good rows constant, and replace the remaining row by the coordinate \(x\). Generically the rows are distinct and 24 sums are squares. If \(b_*\) is the fifth column, adjoining \(\sqrt{x+b_*}\) gives the connected double cover \(X_5\to X_4\). Independence of the radicands proves the last sum is nonsquare in \(\mathbb Q(X_4)\). The original defective row specializes at a rational point of \(X_4\); the four complete rows lift to points of \(X_5\) that duplicate existing rows. An additional rational row with distinct coordinates and nonnegative sums would give an integer witness after opposite translation and clearing square denominators.

## Table 27 and its Jacobian

The input is table 27 of the public catalogue of 55 near-grids posted by **@xiaochuansun114514-sudo** on December 3, 2026. The original coordinates and time-stamped attribution appear in *catalog27-source.txt*. Columns 1, 2, 3 and 5 are good in its fifth row. The remaining sum is \(16{,}193{,}277{,}196{,}425\), strictly between \(4{,}024{,}087^2\) and \(4{,}024{,}088^2\). All 24 square roots are recorded in *row_extension_certificate.json*. [Original catalogue notes](https://lefttosolve.com/p/mse-3099983/agent.txt)

Every nonempty subset \(S\) of the five columns gives a quotient \(D_S\) of \(X_5\), with equation \(y^2=\prod_{j\in S}(x+b_j)\). Its differentials pull back to the sign-change deck character \(S\): changing the sign of the \(j\)-th root negates \(y\) precisely when \(j\in S\), and the hyperelliptic involution acts by minus one on differentials. Distinct characters have disjoint eigenspaces over \(\mathbb Q\). The ten triples, five quadruples and full set contribute ten genus-one spaces, five genus-one spaces and one genus-two space. Their dimensions sum to seventeen. The induced map from the Jacobian of \(X_5\) to the product of the quotient Jacobians is therefore an isogeny, since its map on differentials is an isomorphism. Its rational ranks add.

| Quotients | Certified lower bounds for rational rank |
|---|---|
| Ten triples, in lexicographic column order | \(4,4,5,4,4,4,4,4,4,4\), totaling 41 |
| Five quadruples | 4 each, totaling 20 |
| Genus-two quotient using all columns | 4 |
| Genus-seventeen Jacobian | **65** |

The full curve and its genus-two quotient both exceed the rank threshold for classical Chabauty. The calculation gives lower bounds and leaves their sets of rational points undetermined.

### Descent and torsion

For an odd-degree split model \(y^2=\prod(X-e_j)\) with its point at infinity as origin in the Jacobian, evaluation of \(X-e_j\) on degree-zero divisors gives a square-class homomorphism killing doubles. For a point off the branch locus the value is \(X(P)-e_j\). For a reduced monic Mumford polynomial \(U\) of degree \(g\) it is \((-1)^gU(e_j)\). At \(W_i=(e_i,0)\), use \(e_i-e_j\) for \(j\ne i\), and \(\prod_{k\ne i}(e_i-e_k)\) for \(j=i\). The product relation makes the last coordinate redundant. These standard evaluation formulas follow from Weil reciprocity and \(\operatorname{div}(X-e_j)=2(W_j-\infty)\). The rank bounds use only that these maps are homomorphisms killing doubles.

For a triple we use halves of each table point \(P=(a,\prod\sqrt{a+b_j})\). Write \(r_j=-\sqrt{a+b_j}\), \(h=a+\sum_{i<j}r_ir_j\), \(s=-y-(\sum r_i)(h-a)\). Direct tangent doubling verifies \(2(h,s)=P\). For a quadruple choose one anchor \(b\), put \(d_j=b_j-b\) on the other three columns and \(D=\prod d_j\). The substitution \(X=D/(a+b),\ Y=Dy/(a+b)^2\) gives \(Y^2=\prod(X+D/d_j)\). Subtract \((0,D)\) from each point and halve the difference on that elliptic model. The quartic point over the anchor root maps to infinity, and the other three branch points map to the three finite points of order two. The two smooth points above infinity on the quartic map to the two points with coordinates \(X=0, Y=\pm D\). Every table coordinate used in this change of variables is finite and has \(a+b>0\). All the rational square roots and doublings used here are checked exactly.

For the genus-two quotient take the five signed roots \(r_j\) with product \(-y\), and write \(s_k\) for their elementary symmetric functions. Put

$$U(t)=(a-t)^2+s_2(a-t)+s_4,\qquad W(t)=s_1(a-t)^2+s_3(a-t)+s_5.$$

The even and odd parts of \(\prod_j(r_j+z)\), where \(z^2=a-t\), give \(f(t)=W(t)^2+(t-a)U(t)^2\). The effective divisor cut out by \(U=0,\ y=W\), less \(2\infty\), doubles to \([P-\infty]\). Indeed \(y-W\) vanishes twice along that divisor and once at \((a,-y)\); its pole at infinity has order five. The calculation checks \(U(a)\ne0\) and all \(U(e_j)\ne0\). Any repeated zero of \(U\) contributes with its multiplicity, since the curve is unramified over the zeros of \(U\), by the verified nonvanishing at the branch points. The second evaluation uses \(U(e_i)=\prod_{j\ne i}(r_i+r_j)\). [Explicit hyperelliptic halving formulas](https://arxiv.org/abs/1809.03061)

The input classes on each factor consist of the first two elliptic Weierstrass classes or the first four genus-two Weierstrass classes, followed by the available halves. By the Mordell–Weil theorem, the dimension of the rational group modulo doubling equals its rank plus \(\dim J[2](\mathbb Q)\). All branch points are rational on these odd-degree models. We subtract **two** on every elliptic curve and **four** on the genus-two Jacobian, regardless of the dimensions detected for the particular torsion representatives.

### Arithmetic replay

Run from this directory with standard Python 3.10 or later.

    python -I check_algebra.py | cmp - row_extension_certificate.json
    python -I verify_residues.py | cmp - residue-minors.json

The first program uses signs and valuations at primes through 251. The independently written second program reconstructs half-point classes using products of sums of signed roots, selects odd-prime Legendre symbols on unit coordinates, and checks integer determinants by fraction-free elimination. Each of the 16 binary minors in *residue-minors.json* has determinant \(1\) or \(-1\); the rows and their order, the coordinates, and the primes are given there. The Legendre symbols are homomorphisms on the subgroup generated by the indicated units. Both programs return 65. These are exact arithmetic certificates attached to a written geometric proof.
