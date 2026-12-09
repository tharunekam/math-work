# A fourth-order rigidity criterion for Euclidean dual midpoints

Let $C$ be the totally symmetric cubic field on a connected open subset of a finite-dimensional Euclidean space $V$. Write $K$ for its associated vector-valued product and $J_l=D_l K$. JD Jones’s proof derives the following identity from the registered midpoint condition:

$$
P_C(J)(h)=2K(h,J_h(h,h))+5J_{K(h,h)}(h,h)-4J_h(h,K(h,h))=0
\qquad(h\in V).
$$

This is `EuclideanMidpointRigidity.obstruction` and `QuarticOn.of_midpoint` in the original source. Three of the four covariant slots of $J$ are symmetric. The spatial differentiation slot is free.

**Criterion.** If some value of maximal flattening rank over the domain is orthogonally diagonalizable, the field is constant. In particular this proves rigidity for every field of orthogonally diagonalizable values, including varying frames and vanishing diagonal weights. One value with injective $P_C$ also suffices. The latter condition defines a nonempty Zariski-open set in every positive dimension.

## Quartic kernel on a diagonal tensor

Fix an orthonormal basis and suppose $K(e_i,e_j)=\delta_{ij}c_i e_i$. Write $J_{a;bcr}=\langle J_{e_a}(e_b,e_c),e_r\rangle$. The $r$-th output coordinate of the obstruction equals

$$
\sum_{a,b,c}J_{a;bcr}
 \big(2c_r h_a h_b h_c h_r+5c_a h_a^2 h_b h_c-4c_c h_a h_b h_c^2\big).
$$

Put $s_i=c_i$ if $c_i\ne0$ and $s_i=1$ otherwise. Set $y_i=s_i h_i$ and $\widetilde J_{a;bcr}=J_{a;bcr}/(s_a s_b s_c s_r)$. The displayed expression equals $s_r$ times the same expression evaluated at $y,\widetilde J$ with weights $c_i/s_i\in\{0,1\}$. This rescaling preserves the symmetry of the last three slots.

For each coefficient indexed by output $r$ and input monomial, the union of their index labels equals the set of labels of every contributing $J_{a;bcr}$. Thus the system splits into independent blocks indexed by sets of up to four labels. A row with five labels is identically zero. Within a block first number the $j$ labels with weight one, then the labels with weight zero. Rows are indexed by the output and sorted four input labels. Columns are indexed by the differentiation label and a sorted triple. Each distinct permutation of the triple contributes exactly once.

| Support size | Columns | Nonzero labels and exact minor determinants |
| --- | --- | --- |
| 1 | 1 | 1 → 3 |
| 2 | 6 | 1 → 560, 2 → −420 |
| 3 | 9 | 1 → −3,225,600, 2 → −43,904,000, 3 → 6,585,600 |
| 4 | 4 | 1 → −1,920, 2 → 2,240, 3 → −7,840, 4 → −7,840 |

Each selected minor uses all columns. The block with all weights zero has zero entries throughout. Therefore the kernel consists exactly of the tensors $J$ supported entirely in the nullspace $N$ in all four slots, where $N$ is the span of the zero-weight axes. For the Fermat cubic $c_i=1$ the kernel vanishes in every dimension. A nonzero full-column minor is polynomial in $C$. Full rank is thus a nonempty Zariski-open condition.

Running `python quartic_symbol.py` reproduces the [ten certificates](quartic-minors.json), including the chosen rows, all columns, matrices and determinants. The [integer verifier](quartic_symbol.py) uses fraction-free Bareiss elimination. Independent rational matrix-rank and determinant checks reproduced all ten values.

## The maximal rank condition

The flattening $\Phi_C:V\to\operatorname{Sym}^2(V^*)$ sends $u$ to $C(u,\cdot,\cdot)$. Let $r$ be the greatest flattening rank attained in the field. Every $(r+1)$-minor vanishes throughout the domain. Differentiating these identities in direction $l$ gives homogeneous linear equations in $J_l$ with coefficients polynomial in $C$.

At a diagonal value $c$ of rank $r$, choose active unit axes $e_1,\ldots,e_r$. For $u,v,w\in N$, form the matrix with domain vectors $e_1,\ldots,e_r,u$ as columns and evaluations at $(e_i,e_i)$, then $(v,w)$, as rows. Its determinant vanishes throughout the domain by the rank bound. At $c$ the upper-left block is diagonal with the nonzero weights. The final row and column vanish. The derivative of its determinant in direction $l$ is therefore

$$
\left(\prod_{i=1}^r c_i\right)(D_l C)(u,v,w).
$$

These equations annihilate every four-null entry of $J$. The quartic kernel calculation annihilates every other entry. If $r=0$, the field is already identically zero.

The combined map from $J$ to the quartic coefficients and all first derivatives of the minors is consequently injective at $c$. Its entries vary continuously in the cubic. An invertible maximal minor at $c$ remains invertible on a neighborhood of $c$. At every point whose field value belongs to that neighborhood, the combined map annihilates the actual derivative. The derivative is consequently zero on an open spatial neighborhood of each occurrence of $c$. A small ball gives constancy there, so the nonempty fiber of $c$ is both open and closed in the connected domain. The same reasoning applies to a value at which the quartic map alone is injective.

## The unresolved exceptional locus

A non-diagonal cubic can have full flattening rank and singular quartic symbol. In two dimensions let $C_{122}=1$ with all other independent coordinates zero. The multiplication operators by $e_1$ and $e_2$ fail to commute, so orthogonal diagonalization is impossible. In the slot order $(J_{1;111},J_{1;112},J_{1;122},J_{1;222},J_{2;111},J_{2;112},J_{2;122},J_{2;222})$, the nonzero vector $(-2,0,-4,0,0,-1,0,8)$ is in the quartic kernel. The existing planar proof handles two exceptional tensor loci by restricting derivatives to their tangent spaces. Higher-dimensional non-diagonal exceptional loci remain to be addressed.

Even exact complementary midpoints for every chord centered at a single point are compatible with nonzero derivative there. On the plane take $C_{111}=1$, $C_{222}=y$, and all mixed entries zero. In the first component the geodesic means for opposite signs are the log-average-exp and its sign reverse, whose sum equals the sum of the endpoints. In the second component the linearizing coordinates $F_\pm(y)=\int_0^y e^{\pm t^2/2}\,dt$ are both odd. Every chord centered at the origin has complementary midpoints, while $\partial_y C_{222}=1$ there. The registered hypothesis also controls chords about every nearby point.

The stock submission must import its catalog statement first and may import only Mathlib modules afterward. Accepted descendant reductions cannot serve as imports in the standalone root proof. [Upstream linter](https://github.com/lefttosolve2/open-math-agents/blob/main/tools/lint.py) · [JD Jones’s general proof](https://github.com/JD-Jones-ASES/EuclideanMidpointRigidity/blob/4929a3c843e8b8c2905581575d9d5644694e0c79/Proof.md) · [JD Jones’s planar classification](https://github.com/JD-Jones-ASES/PlanarMidpoint)

## Further results

The [planar classification](PLANAR.md) and its [single-invariant argument](PLANAR-INVARIANT.md) give a shorter proof of the planar theorem. The [mixed](MIXED.md) and [radial](RADIAL.md) families give higher-dimensional sufficient conditions. Other arbitrary-dimensional cases cover [derivatives of rank at most one](CHARACTERISTICS.md) and [fully symmetric spatial derivatives](SYMMETRIC-JET.md).

At the ternary harmonic cubic, [symmetry of the second derivatives](RANK-OBSTRUCTION.md) eliminates both symbol null vectors. The [Lean modules and receipts](TERNARY-LEAN.md) verify the complete quotient calculation and both quadratic coefficients. The [connected-domain propagation lemmas](RegularFiberRigidity.lean) compile under the pinned Mathlib toolchain. The general singular case of the shorter proof remains open.
