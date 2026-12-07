# A real conic cannot contain a positive distinct grid on the four-cubic variety

**Theorem.** Let \(X\subset\mathbf P^8_{\mathbf R}\) have root coordinates \(z_{ij}\) and equations
\[
 z_{ij}^3+z_{11}^3=z_{i1}^3+z_{1j}^3\qquad (2\le i,j\le3).
\]
No nondegenerate real projective conic contained in \(X\) passes through a point with nine pairwise distinct positive roots. Together with the projective-line obstruction, this excludes positive distinct points on curves of degrees one and two contained in \(X\). It leaves open the existence of individual rational or integral grids.

A real conic with a real point admits a parametrization by nine real binary quadratics \(q_{ij}\) with no common zero over \(\mathbf C\), spanning the three-dimensional space of binary quadratics. Suppose such a parametrization exists, and fix a parameter and a scale at which the nine values are positive and distinct. Reorder the rows and columns so the values increase in both directions at this parameter. This is possible because their cubes are an additive grid. The proof first shows that these orders persist at every nonzero real parameter vector. It then contradicts them by averaging over a finite group attached to just two of the rows.

## 1. Every pair in a row or column consists of coprime, independent quadratic forms

First suppose an aligned pair in one row is proportional, say \(aH,bH\). Its cubic gap is \(cH^3\), with \(c=b^3-a^3\ne0\) by distinctness at the positive point. In each parallel pair, division by \(H\) gives rational functions \(x,y\) on \(\mathbf P^1\) with \(y^3-x^3=c\). Such functions must be constant: if \(x\) were nonconstant, \(dx/y^2\) would be a nonzero everywhere regular differential on \(\mathbf P^1_{\mathbf C}\). At a zero of \(y\), use \(dx/y^2=dy/x^2\), since \(x\ne0\) there. At a pole, \(x\) and \(y\) have the same order \(m\), and the differential has order \(m-1\ge0\). The sphere has no such nonzero differential. Thus both entire columns consist of multiples of \(H\). The perpendicular gaps between the first row and either other row are now nonzero multiples of \(H^3\) as well. Applying the same argument in the third column makes every entry a multiple of \(H\), contrary to the three-dimensional span. Transposition deals with a proportional pair in one column.

Two independent real quadratics sharing a nonreal zero would share its conjugate and would be proportional. It remains to exclude a shared real zero \(v\) of a pair in a column. Their cube gap has vanishing order at least three at \(v\). The other two parallel pairs have equal real values at \(v\). If either pair had nonzero values there, its factorization
\[
 g^3-f^3=(g-f)(g^2+gf+f^2)
\]
would force the nonzero quadratic \(g-f\) to vanish to order at least three. Consequently both rows vanish entirely at \(v\). The column gaps computed in these rows now vanish to order at least three. In the remaining row all three values at \(v\) are equal, and their common value is nonzero by basepoint-freeness. The same factorization forces the differences in this last row to vanish identically, contradicting distinctness. Again transpose for the other direction. The use of vanishing order works in any local coordinate, including the parameter at infinity.

## 2. Three different involutions preserve every strip gap

Fix any two rows. Write their forms as \(f_j,g_j\), so
\[
 D=g_j^3-f_j^3 \qquad (j=1,2,3)
\]
is a common nonzero binary sextic. The ratio \(g_j/f_j\) is a real map of degree two, by Step 1. Its function-field extension is separable quadratic, so it has a unique nonidentity deck transformation \(\tau_j\in\mathrm{PGL}_2(\mathbf R)\). This involution interchanges the two points of every unramified fiber. The zero divisor of \(D\) is the union, with multiplicities, of the fibers over the three cube roots of unity. Each deck transformation preserves this divisor.

Here are two facts about the pencils used below.

* For any matrix \(T\) representing a deck transformation, the pullbacks \(f_j\circ T,g_j\circ T\) are common scalar multiples of \(f_j,g_j\). This follows from equality of the ratios and coprimality of the two homogeneous forms. Their span is the unique two-dimensional eigenspace of the action of \(T\) on quadratics. Indeed the two eigenvalues of a lift of a nontrivial projective involution over \(\mathbf C\) are \(u,-u\); those on quadratics are \(u^2,-u^2,u^2\).
* Inside a fixed pencil, \(g^3-f^3\) determines the ordered pair up to \((f,g)\mapsto(-g,-f)\). To see this, use the two independent pencil generators as indeterminates. Evaluation on them is injective on homogeneous cubics because their ratio is nonconstant. For the cubic \(Y^3-X^3\), the Hessian determinant is \(-36XY\). Under an invertible linear substitution the Hessian determinant transforms by its squared determinant. Thus a second presentation has its product of linear factors proportional to \(XY\). Unique factorization forces the two factors to be scalar multiples of \(X,Y\), in one order or the other. Comparison of their cube coefficients gives exactly the two real choices asserted.

If two deck transformations coincided, their pencils would coincide. The first choice for two representations repeats roots at the chosen positive point. The reflected choice makes two of the positive values negatives of positive values. Both are impossible, so the three involutions are distinct.

The group \(\Gamma=\langle\tau_1,\tau_2,\tau_3\rangle\) is finite. Indeed the three fibers contain at least four distinct points: a degree-two rational map has at most two ramification points, as witnessed by the nonzero quadratic Jacobian of its two quadratic coordinates. An automorphism of the projective line fixing three distinct points is the identity, so the group preserving a finite set of at least three points injects into its permutation group.

## 3. All aligned root differences are definite

The real zeros of \(D\) are precisely those of \(g_j-f_j\) for every \(j\), with matching multiplicities, since the second factor in the displayed factorization is positive at any nonzero real vector by coprimality.

If there is one double real zero, all three decks fix it. A finite real projective group fixing a real point has order at most two: send it to infinity, average the real orbit of a finite point to obtain a common finite fixed point, and conjugate to a finite subgroup of real scalings. If instead there are two distinct real zeros, every deck interchanges them, as they form the two-point fiber over 1. In a finite group preserving an unordered real pair, the subgroup fixing both has order at most two by the same scaling argument; hence at most two group elements interchange them. Both cases contradict the three distinct deck involutions.

Therefore the real binary quadratic \(g_j-f_j\) has no real projective zero. Its sign at the chosen positive parameter determines its sign everywhere. Apply the argument to every pair of rows and, separately, to every pair of columns. In particular the quadratic forms in the first row are strictly ordered as forms:
\[
 q_{11}(v)<q_{12}(v)<q_{13}(v)\quad\hbox{for every nonzero }v\in\mathbf R^2.
\]

## 4. The three representations are conjugate up to reflection

Return to one fixed pair of rows, including the first row as \(f_j=q_{1j}\). The zeros of \(g_j-f_j\) are a pair of nonreal conjugates. Its deck interchanges them, so \(\det\tau_j<0\): a real fractional linear transformation of positive determinant preserves the upper half-plane.

Let \(\Gamma^+\) be the positive-determinant subgroup. It is cyclic. For a direct proof, lift the finite projective group to all its real matrices with absolute determinant one. There are precisely two such lifts per projective element. The resulting finite matrix group preserves a positive definite inner product by averaging. In an orthonormal basis its positive-determinant elements are rotations, whose finite subgroups and their quotients are cyclic. The negative-determinant coset contains three distinct involutions, so \(|\Gamma^+|\ge3\).

There are either two or three distinct upper-half-plane zeros of \(D\), since it has degree six, at least four distinct roots, and no real roots. The action of \(\Gamma^+\) on them is faithful. A nonidentity real fractional linear transformation has at most one fixed point in the upper half-plane: otherwise the conjugate lower points would also be fixed. A cyclic subgroup of the permutation group on at most three letters has order at most three. Thus \(|\Gamma^+|=3\), and \(\Gamma\) has order six. The three negative elements are all involutions. If \(r\) generates \(\Gamma^+\) and \(s\) is any negative element, \((rs)^2=1\) implies \(srs=r^{-1}\). Consequently \(s,rs,r^2s\) are conjugate under rotation by \(r\).

In the normalized finite matrix group \(\widetilde\Gamma\), a lift of each \(\tau_j\) has eigenvalues \(1,-1\): its determinant is \(-1\) and its trace is zero. Its two-dimensional eigenspace on binary quadratics consequently has eigenvalue \(+1\). Thus the lift fixes \(f_j\) and \(g_j\) exactly, so also fixes \(D\) exactly. The lifts of the three generators together with \(-I\) generate \(\widetilde\Gamma\); all of them fix \(D\).

Conjugacy now transports \((f_1,g_1)\) to the pencil of each \((f_j,g_j)\) by a matrix in \(\widetilde\Gamma\). The transported pair has exactly the same cube difference \(D\). By the fixed-pencil uniqueness in Step 2, for each \(j\) the form \(f_j\) belongs to the \(\widetilde\Gamma\)-orbit of either \(f_1\) or \(-g_1\).

## 5. Averaging contradicts the perpendicular order

Fix any nonzero \(v\in\mathbf R^2\) and put
\[
 A(h)=\sum_{M\in\widetilde\Gamma} h(Mv).
\]
This functional is constant on each orbit of forms. Step 4 gives at most two distinct values among \(A(f_1),A(f_2),A(f_3)\). Step 3, applied in the perpendicular direction, gives the strict inequalities \(A(f_1)<A(f_2)<A(f_3)\), since every \(Mv\) is nonzero. This contradiction proves the theorem.

## A three-representation strip as a control

The single-strip statement permits three real representations. Here is a rational example against which to check the role of the final perpendicular inequality. Set \(M=x^2+3y^2\), \(E=x^2-3y^2\), \(f=M+16E\), \(g=16M+4E\), and let
\[
 R(x,y)=((-x-3y)/2,(x-y)/2).
\]
The three pairs \((f,g)\circ R^j\), \(j=0,1,2\), have the same cube gap. Indeed \(R^3=I\), \(M\) is invariant, and
\[
 g^3-f^3=4095M^3-1008(4E^3-3M^2E).
\]
The last parenthesis is the real part of \((x+i\sqrt{3}\,y)^6\); under \(R\) its linear base is multiplied by a cube root of unity. All three widths \(g-f=15M-12E\) and their rotations are positive definite. The three first entries have equal average around the rotation orbit, so cannot be globally strictly ordered. This exhibits exactly the compatibility issue used in Step 5.

## Relation to the sextic literature

Bruce Reznick classifies representations of complex binary sextics as sums of two cubes of quadratic forms. Daniel Yaqubi and Madjid Mirzavaziri discuss real sextics and a hyperbolic-triangle criterion in their preprint. A cube difference is a cube sum after negating one summand. The argument above gives the needed real-strip facts directly. The grid deduction uses the perpendicular strip gaps to impose a strict order on three members of at most two finite-group orbits. It makes no priority claim for the sextic classification.

- Bruce Reznick, "Equal sums of two cubes of quadratic forms", International Journal of Number Theory. [Published paper](https://doi.org/10.1142/S1793042120400308), [preprint](https://arxiv.org/abs/2002.00888).
- Daniel Yaqubi and Madjid Mirzavaziri, "Self-driving taxicab numbers: polynomials that are sums of two cubes in several ways", 2026 preprint. [HAL record](https://hal.science/hal-05890387v1).
