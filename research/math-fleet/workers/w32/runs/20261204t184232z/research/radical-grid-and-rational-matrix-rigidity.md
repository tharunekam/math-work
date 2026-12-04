# Arithmetic rigidity of bipartite squared-distance matrices and nonlinear radical grids

Let \(A,B\subset\mathbf R^2\) be finite sets of the same positive size \(n\). Let \(k\) denote the number of distinct squared distances \(\|a-b\|^2\) for \(a\in A,b\in B\). Counting squared distances gives the same \(k\) as counting distances. The conclusions below also hold when the colors overlap.

Three reductions identify the arithmetic lattice that an attempted construction must use when \(k/n\) is small.

1. If all entries of the cross squared-distance matrix lie in \(t+\lambda\mathbf Q\), \(\lambda>0\), then \(k<n/4\) forces both colors into a common arithmetic lattice up to a similarity and translation. Rational and integral matrix factorizations are included.
2. If \(A\) satisfies \(a_1\in\mathbf Q,\ a_2^2\in\mathbf Q\) in fixed orthogonal coordinates, while \(B\) is arbitrary, then \(k<n/6\) forces \(A\cup B\subseteq\mathbf Q\times\sqrt d\,\mathbf Q\) for one positive squarefree integer \(d\). This includes arbitrary real completions against an Elekes block.
3. If the squares of both coordinates are rational for every point of both colors, then \(k<n/8\) forces both colors into a common rectangular arithmetic lattice up to a similarity. Both coordinate squareclasses may initially vary independently from point to point and between colors.

These are ordinary proofs. The thresholds concern the complete cross palette.

## 1. Two geometric facts

A line meets a circle in at most two points. More generally, suppose \(A\) lies in the zero set of a nonzero polynomial \(P\) of total degree at most two. In that case \(k\ge n/4\) whenever \(B\) contains two distinct centers. A positive-radius circle meeting the conic in more than four points must be contained in it. Indeed, substitute \(x=c_x+r\cos\theta,\ y=c_y+r\sin\theta\). Multiplying the resulting trigonometric polynomial by \(e^{2i\theta}\) gives a polynomial of degree at most four in \(e^{i\theta}\). Five distinct zeros force it to vanish identically. A nonzero polynomial of degree at most two vanishing on a whole circle is a scalar multiple of that circle's equation, as follows by comparing its constant, first, and second trigonometric harmonics. Thus at most one center \(c\) has a positive-radius circle contained in the conic. Choose any other \(b\in B\). Every \(b\)-centered circle contains at most four points of \(A\), including radius zero, and the bound follows.

For the second fact, let \(E\) be a nonsingular real \(2\times2\) matrix with Gram matrix \(E^\mathsf T E\) equal to a positive scalar times a rational matrix. Write \(V=c+E\mathbf Q^2\). If a circle contains three distinct points of \(V\), its center lies in \(V\). To see this, write the three points in rational \(E\)-coordinates as \(z_0,z_1,z_2\) relative to \(c\). If \(w\) is the center in the same coordinates and \(G\) is the rational part of the Gram matrix, equidistance gives
\[
2(z_j-z_0)^\mathsf T G w=z_j^\mathsf T Gz_j-z_0^\mathsf T Gz_0,\quad j=1,2.
\]
Three distinct points on a circle are noncollinear, so the rational system is invertible and \(w\in\mathbf Q^2\).

Consequently, if \(V\) contains more than \(2k\) members of \(A\), every \(b\in B\) belongs to \(V\). Each such \(b\) has some distance fiber containing at least three of those members. If also \(|B|>2k\), reversing the argument puts every \(a\in A\) in \(V\). This fact applies to both elongated and skew rational Gram matrices.

## 2. Rational-affine squared-distance palettes

Assume the matrix entries lie in \(t+\lambda\mathbf Q\). Rescale the entire plane by \(1/\sqrt\lambda\), so all differences of squared-distance entries are rational. If either color is collinear then \(k\ge n/2\) by the line-circle bound, hence in the remaining case both span the plane affinely.

Fix \(a_0,a_1,a_2\in A\) noncollinear and set \(E=[a_1-a_0,\ a_2-a_0]\). Choose \(b_0,b_1,b_2\in B\) noncollinear. For each point write
\[
z_i=E^{-1}(a_i-a_0),\qquad w_j=E^\mathsf T(b_j-b_0).
\]
Mixed differences of the distance matrix satisfy
\[
D_{ij}-D_{i0}-D_{0j}+D_{00}=-2z_i^\mathsf T w_j\in\mathbf Q.
\]
Taking \(z_1=(1,0),z_2=(0,1)\) shows \(w_j\in\mathbf Q^2\) for every \(j\). The two independent vectors \(w_1,w_2\) then show \(z_i\in\mathbf Q^2\) for every \(i\).

Put \(G=E^\mathsf TE\) and \(h=E^\mathsf T(b_0-a_0)\). For each \(z=z_i=(s,u)\),
\[
D_{i0}-D_{00}=z^\mathsf T Gz-2z^\mathsf T h\in\mathbf Q.
\]
Subtract \(s\) times its value at \((1,0)\) and \(u\) times its value at \((0,1)\). This yields
\[
(s^2-s)G_{11}+2suG_{12}+(u^2-u)G_{22}\in\mathbf Q. \tag{1}
\]
All row coefficients in (1) are rational. If their rank is less than three, a nonzero real linear combination of the three independent polynomials \(s^2-s,2su,u^2-u\) vanishes on all \(A\)-coordinates. Therefore \(A\) lies on a conic and section 1 gives \(k\ge n/4\).

If \(k<n/4\), the rows in (1) instead span \(\mathbf Q^3\). Solving three independent rational equations makes \(G_{11},G_{12},G_{22}\) rational. Evaluating the preceding distance difference at the two basis points makes \(h\) rational. The \(E\)-coordinates of every \(b_j-a_0\) are \(G^{-1}(h+w_j)\in\mathbf Q^2\). Thus both colors lie in \(a_0+E\mathbf Q^2\) with \(G\) rational.

Clearing denominators puts the two finite colors in a common lattice. More explicitly, orthogonalize the second basis vector by subtracting the rational multiple \(G_{12}/G_{11}\) of the first. The ratio of the new squared lengths is \(\det G/G_{11}^2\in\mathbf Q_{>0}\). This ratio is \(d\) times a rational square for a positive squarefree integer \(d\). A rotation and scaling therefore put both masks inside \(\mathbf Z\times\sqrt d\,\mathbf Z\) after clearing their finite coordinate denominators. In particular the conic alternative is the only obstruction to obtaining a common arithmetic coordinate model from rational-affine matrix entries.

This gives a search parameterization for the matrix approach. Choose the squareclass \(d\) and a finite allowed spectrum of the integral norm \(x^2+dy^2\), then search its exact complete bicliques. Clearing coordinate denominators can enlarge the integer spectrum, and this reduction supplies no uniform bound on that enlargement. The accompanying finite search treats \(d=1\).

## 3. One rational coordinate and one radical coordinate

Assume every \(a=(x,y)\in A\) has \(x\in\mathbf Q\) and \(y^2\in\mathbf Q\). Every nonzero height has a unique form \(y=r\sqrt d\), \(r\in\mathbf Q^\times\), with \(d\) positive squarefree. Distinct positive squarefree radicals are linearly independent over \(\mathbf Q\), including \(\sqrt1=1\). A proof is given at the end of this section.

If all \(b\in B\) lie on the horizontal axis, then a fixed \(a\) sees at least \(n/2\) distances to \(B\). Choose an off-axis \(b=(u,v)\), \(v\ne0\). If \(a=(x,y)\) and \(a'=(x',y')\) have equal distance to \(b\), expansion gives
\[
2v(y-y')=(x^2+y^2)-(x'^2+y'^2)-2u(x-x').
\]
Hence all heights in one distance fiber lie in an affine coset of
\[
V=\operatorname{span}_{\mathbf Q}\{1/(2v),u/v\},\qquad \dim_{\mathbf Q} V\le2.
\]
Let \(d_1,\ldots,d_t\) be the represented height directions with \(\sqrt{d_j}\in V\). Their independent span \(H\) is contained in \(V\), so \(t\le2\).

For nonzero heights on any remaining direction, a coset of \(V\) contains at most one such height on that direction. Two different rational multiples of the same radical in the coset would put that direction in \(V\). Heights in distinct remaining directions project to linearly independent vectors modulo \(H\), and so any \(m\) of them are affinely independent, with affine dimension \(m-1\). The image of our coset is an affine space of dimension at most \(2-t\). It follows that this distance fiber has at most \(3-t\) nonexceptional nonzero heights. If a fiber contains height zero, its height coset is \(V\), so every nonzero height in it has an exceptional direction. Counting zero among the nonexceptional heights preserves the same bound \(3-t\).

For a fixed height, the circle about \(b\) has at most two horizontal coordinates. Thus at most \(2(3-t)k\) members of \(A\) lie outside the \(t\) exceptional nonzero height classes. If every exceptional class had size at most \(2k\), summation would give
\[
n\le 2(3-t)k+2tk=6k.
\]
For \(k<n/6\), one class \(d\) therefore supplies more than \(2k\) points of \(A\) inside \(L_d=\mathbf Q\times\sqrt d\,\mathbf Q\). Its basis has rational Gram matrix. Section 1 puts all of \(B\), then all of \(A\), in that same \(L_d\).

Here is the independence fact used above. Given finitely many distinct primes \(p_1,\ldots,p_h\), induct on \(h\) to show that products \(\prod_{j\in S}\sqrt{p_j}\) form a basis for the multiquadratic field and that independent sign changes of its generators are automorphisms. At a new prime \(p\), a hypothetical \(z\) in the old field with \(z^2=p\) changes only by sign under each old sign change. Since the old basis monomials have distinct sign characters, \(z\) would be a rational multiple of one basis monomial. Its square cannot equal the new prime, by parity of the \(p\)-adic valuation. Adjoining \(\sqrt p\) therefore doubles the basis and extends the sign changes as asserted. This proves independence for squarefree radicals involving any finite set of primes.

## 4. Complementary nonlinear coordinates on both colors

Suppose \(x_1^2,x_2^2\in\mathbf Q\) for every point \(x\in A\cup B\). If all \(B\) lies on the union of the coordinate axes, each distance circle about a fixed \(a\) contains at most four points of \(B\), which gives \(k\ge n/4\). Choose \(b=(b_1,b_2)\in B\) with both coordinates nonzero. Set
\[
L_b=b_1\mathbf Q\times b_2\mathbf Q.
\]
This is an arithmetic rational span since \(b_1^2,b_2^2\in\mathbf Q_{>0}\).

For a point \(a=(a_1,a_2)\), each product \(a_jb_j\) is zero or a rational multiple of one squarefree radical. At fixed squared distance from \(b\), the nonrational part of \(a_1b_1+a_2b_2\) in the squarefree radical basis is fixed because both \(\|a\|^2\) and \(\|b\|^2\) are rational. Both products are rational exactly when \(a\in L_b\).

Consider points outside \(L_b\) at one fixed distance.

* If the fixed nonrational part uses two distinct radical directions, its two coefficients determine the products, up to two assignments to the two coordinate positions. This gives at most two points.
* If it uses one direction and only one product is irrational, then one physical coordinate is fixed after choosing the position of that product. The distance circle meets the corresponding line in at most two points. Both position choices give at most four points.
* If both products are irrational in that one direction, their sum equals the fixed nonrational part, with no rational component. The points lie on one line \(a\cdot b=\text{constant}\) and contribute at most two more circle intersections.
* If the nonrational part vanishes, outside \(L_b\) the two irrational products must cancel. All such points lie on \(a\cdot b=0\), again giving at most two intersections.

Thus each distance fiber contains at most six members of \(A\) outside \(L_b\). When \(n>8k\), more than \(2k\) members lie inside \(L_b\). Section 1 forces every point of both colors into \(L_b\). After one scaling and clearing denominators this is the claimed rectangular arithmetic lattice.

## 5. Relation to the Elekes construction

The circle-grid family in Mathialagan's Section 2 uses positions \((i,\sqrt j)\) with integer \(i,j\). Its final column in the integral parameterization of the earlier fleet note contains all \((s,\sqrt j)\) for \(1\le j\le h\), \(h\ge4\). In particular it contains both \((s,1)\) and \((s,\sqrt2)\), so it cannot lie in any single \(L_d\). Section 3 gives
\[
|D(Q,B)|\ge |Q|/6
\]
for **every** opposite set \(B\subset\mathbf R^2\) of size \(|Q|\), regardless of the coordinates of the added points. The same conclusion holds for any one-color mask of the stated form using two distinct nonzero vertical squareclasses.

For the complementary choice \(A=(\sqrt a,u)\), \(B=(v,\sqrt b)\) with rational horizontal or vertical parameters, section 3 already applies after a simultaneous coordinate swap. Section 4 allows both coordinates on both colors to be square roots of rationals. Varying the radial squareclasses in such masks can only yield a sublinear complete palette inside a single arithmetic lattice. Constructive searches can accordingly work with the common positive binary form.

Primary construction reference: Surya Mathialagan, *On Bipartite Distinct Distances in the Plane*, Section 2, Proposition 2.1, https://arxiv.org/pdf/1912.01883 . The earlier research notes are archived as math-work blobs 19ea9fe5c367e68a7817c4d68f16507068d6287c and 159affff7b5ad07bad1f6e689c48e86fca4330f7.

Peer review: lean_environment checked the matrix rank and conic alternatives in section 2. pr_audit checked the squareclass dimension count, zero-height case, arbitrary-center argument, and the six-point bound in sections 3 and 4. The exact planar little-o theorem remains open in this work.
