# Uniform small-displacement rigidity with one triangular-lattice vacancy

2026-12-12 UTC. Written mathematics, separate from the native scalar replay. Strengthens VACANCY-LINE-LOCALIZATION.md: the two-slot gain no longer needs a bound on the length of a displaced row. The constant below is universal but not numerically optimized.

## Statement

There exists an absolute M0>0 such that the following holds. Delete at most one label from the unit triangular lattice Lambda. Move finitely many occupied labels by displacements u_lambda of norm at most M<M0, leaving every other occupied label at its original position. If the resulting infinite configuration is one-separated, all occupied displacements are zero.

Consequently, in the finite replacement setting of VACANCY-LINE-LOCALIZATION.md, if the original cluster has injective labels with M<M0 and any nonzero displacement, its full lattice conflict neighborhood has cardinality at least |S|+2. This has no restriction on cluster diameter or number of labels on a row.

The example p=t(e1+e2) with two adjacent vacancies in that note shows that two is sharp, even for arbitrarily small M. This is a statement about small finite perturbations of a known lattice, not a crystallization theorem for original optimizers.

## 1. Full lattice discrete Korn estimate

Write Lambda=Z e1+Z e2, e1,e2 unit at angle 60 degrees, e3=e2-e1. For a finitely supported vector field v on all labels, set

    E(v)=sum_{lambda,d} |v(lambda+d)-v(lambda)|^2,
    S(v)=sum_{lambda,d} |d dot (v(lambda+d)-v(lambda))|^2,

where d runs over e1,e2,e3 and every undirected nearest edge is counted once. Then

    E(v) <= 24 S(v).                                         (1)

Proof by finite Fourier polynomials on the two-dimensional torus. At frequencies alpha,beta the three difference weights are w1=|exp(i alpha)-1|^2, w2=|exp(i beta)-1|^2, w3=|exp(i(beta-alpha))-1|^2. The largest weight w is at most twice the sum of the other two (triangle inequality on the unit circle followed by (a+b)^2<=2(a^2+b^2)). Thus the second largest is >=w/4. For any two distinct unoriented lattice unit axes d,f, the matrix dd^T+ff^T has least eigenvalue 1/2, since |d dot f|=1/2. This applies to complex Fourier vectors by separately applying it to real and imaginary parts. Consequently the weighted sum of squared projections is >=w|vhat|^2/8, while the full difference energy integrand is <=3w|vhat|^2. Integrate by orthogonality of the finite Fourier polynomial terms. At w=0 the comparison is trivial. This proves (1) with no assumption on support size.

## 2. Clean-line Korn estimate with one vacancy

Translate the single vacancy to 0. Call an edge clean when its entire straight lattice row avoids 0. All clean edges have two occupied endpoints. Let S_clean(u) be the sum of squared projected differences on these edges. Extend u to all labels by defining v(0) as the average displacement of the six nearest neighbors of 0 and v=u elsewhere.

We show there is an absolute finite C such that

    S(v) <= C S_clean(u).                                    (2)

The proof uses two explicit finite rigid frameworks. A framework here is infinitesimally rigid if zero projected differences along its edges imply a displacement of the form a+omega Jx, with J rotation by 90 degrees. Three noncollinear vertices joined by all three edges have this property: after subtracting translation, the velocity at a second vertex is perpendicular to its position difference, fixing omega; subtract this rotation and the remaining vertex has zero velocity by two independent projections. Edge-connected unions of such triangles are rigid since two infinitesimal rigid motions agreeing at two distinct sites must coincide. A new vertex attached to two rigid vertices by two nonparallel edges also becomes rigid.

Finite-dimensional estimate used twice: if a linear functional F on the displacement variables vanishes on the kernel of the linear map T of projected edge differences, then |F|^2 <= C_F ||T||^2 for a finite constant C_F. Indeed F factors through the image of T, and that induced functional is bounded on its finite-dimensional Euclidean space. The same statement holds for a finite list of functionals by summing their squared bounds.

### 2a. Missing edges away from 0

For a missing horizontal edge from (a,0) to (a+1,0) with a>=3 or a<=-3, use the following relative lattice coordinates, translated by (a,0):

    A=(0,0), B=(1,0), C=(-1,1), D=(0,1),
    E=(1,1), F=(-1,2), G=(0,2).

The five elementary triangles ACD, CDF, DFG, DGE, BDE form an edge-connected union. All their edges are clean: horizontal rows have second coordinate 1 or 2; the other two row keys are first coordinate or coordinate sum, in [a-1,a+1] or [a,a+2], respectively. None is zero in the given range. The projected difference for the missing edge AB vanishes on the rigid kernel of this patch. The finite-dimensional estimate bounds its square by C1 times the sum of clean projected differences squared in the patch. All horizontal far-edge patches are translates of this one. Rotate by multiples of 60 degrees for the other two directions; rotation preserves projection norms. Each clean edge belongs to at most 100 such patches, because for a fixed choice of direction and a fixed one of the eleven relative patch edges, a specified physical edge determines at most one translation. The deliberately loose bound 100 exceeds 3*11.

### 2b. Missing edges near 0

Use the hexagonal lattice patch H={ (i,j): max(|i|,|j|,|i+j|)<=4 } minus 0 and all its clean nearest-neighbor edges. This finite framework is rigid. Here is a direct geometric proof.

In the sector i,j>=0, i+j<=4, the six interior sites with i,j>=1 form the side-two triangular mesh, a union of four edge-connected elementary triangles, all edges clean. Each boundary site (0,2),(0,3) has two nonparallel clean edges to (1,j-1),(1,j); similarly (2,0),(3,0) attach to the interior by the coordinate interchange. This produces a rigid sector framework containing the two radial sites at distances 2 and 3 on both boundary rays. The six rotated sector frameworks agree at these two sites on each common ray, so their rigid motions coincide. The remaining ray sites at distances 1 and 4 also attach: on the positive e1 ray (1,0) attaches to (1,1),(2,-1) and (4,0) to (3,1),(4,-1), using two clean nonparallel edges in each case. Rotate for all other rays. This covers all of H.

Thus on the kernel of the clean projection map on H, every occupied displacement is a+omega Jx. The extension v(0), as the average at the six nearest neighbors, is then a, since their position sum is zero. In particular all missing edge projections with starting coordinate a in {-2,-1,0,1,2} on any of the three axes (including edges incident to 0) vanish. All their endpoints are in H or at 0. By the finite-dimensional estimate the sum of these finitely many squared projections is <=C2 times the clean squared projection sum on H.

Combining the clean edges themselves, 2a and 2b proves (2) with C=1+100 C1+C2. The constants depend only on the explicit finite frameworks and not on the vacancy, support, or displacement. We do not evaluate them here.

## 3. Nonlinear rigidity independent of support diameter

For a clean edge lambda->lambda+d, write z=u(lambda+d)-u(lambda), s=d dot z. Exact one-separation gives

    2s+|z|^2 >= 0.

On each clean row sum s=0 because u has finite support. Thus the sum of |s| on that row is twice the sum of its negative parts, at most the sum of |z|^2. Summing over clean rows, and using |s|<=2M, gives

    S_clean(u) <= 2M sum_clean_edges |z|^2 <= 2M E(v).

Combine (1) and (2):

    E(v) <= 24 C S_clean(u) <= 48 C M E(v).

If M<1/(48 C), then E(v)=0. The full lattice graph is connected, so v is constant, and finite support makes it zero. For zero vacancies use the same argument with every row clean, C=1, and v=u. Choose M0=min(1/2,1/(48 C)), with C>=1. This proves the statement for zero or one vacancy. No differentiation, limit of finite frameworks, or bound on the support radius is used.

## 4. Exact optimizer consequence and gap

For a finite original cluster S labeled injectively within M0 of lattice sites J, form N={lambda:dist(lambda,S)<1}, so J subset N. The full mixed packing occupies Lambda minus V for V=N minus J and has finite displacement support. If some label is not exact, the theorem implies g=|N|-|S|>=2. The diameter-cover inequality (6) of VACANCY-LINE-LOCALIZATION.md therefore limits the number of disjoint interior conflict components of this kind to floor((|T|-1)/2), now with no row-length hypothesis. This is genuine global optimality applied to an exact count gain; it does not assert that any such component must exist. The existing n/19 nonunit matching and growing bulk charts have not been shown to furnish a common lattice phase or sufficiently many separate interior components. The universal exact original triangle statement remains open.

The Fourier and rigidity arguments here are written mathematics, not Lean-verified. The native 49031044993 verification concerns the six abstract scalar and row variation interfaces of the companion note, not this discrete Korn theorem.
