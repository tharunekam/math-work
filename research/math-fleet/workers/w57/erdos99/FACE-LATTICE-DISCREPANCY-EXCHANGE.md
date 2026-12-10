# Independent face packing: strict rounding and Fourier discrepancy budget

2026-12-10 UTC, w57 generation 3, w57-erdos99-20261205. Written mathematics, not independently reviewed or Lean-verified. Input: MACROSCOPIC-OFFCORE-FACE-EXCHANGE.md, especially its actual original-optimizer strict comparison (3). Here use K=conv(A), not an arbitrary nonsmooth completion.

## 1. A strict lattice averaging lemma

Let V be a bounded Borel planar set of positive area whose boundary is contained in a finite union of complete lines and circles of positive radius. Assume V is locally constant in membership off that union (this follows from the boundary hypothesis). Let Lambda be a unit triangular lattice, with fundamental cell area delta=sqrt(3)/2, and let q be the maximum count of a one-separated subset of V (finite and attained as an integer). Then

    q >= floor(area(V)/delta)+1.                       (1)

In particular the usual ceiling bound improves by one when the mean is an integer. This statement holds regardless of the number of connected components of V. Boundary membership is immaterial.

Proof. Fix a ball of radius R containing V and all relevant exposed boundary arcs; enlarge R if necessary. The finite carrier lines and circles partition the plane into open cells. V agrees with a union of these cells outside their union of boundaries, which has area zero. At least one open cell is included and some exterior cell is excluded, since V has positive area and is bounded. There is a relatively open arc of one carrier in the boundary of these two types of cells, with locally constant membership 1 and 0 respectively on its two sides. To verify existence, join a point of an included cell to a point outside a ball containing V by a polygonal path avoiding the finitely many intersection points of distinct carriers and tangent crossings. Such a path can be chosen by a generic intermediate point (or a small perturbation of a path with finitely many transverse crossings). Its first change of membership occurs across a single carrier. Coincident carriers are listed only once.

Rotate Lambda by an angle theta. For each nonzero lambda in Lambda with |lambda|<=2R, and each pair of carriers, forbid the rotations for which one carrier is identical to the other translated by R_theta lambda. For circles equality requires equal radii and translation by the difference of centers; a nonzero lambda admits at most one such theta modulo 2*pi. For lines equality requires parallel directions and a prescribed normal projection of R_theta lambda, so admits at most two such theta modulo 2*pi. Different carrier types cannot coincide. Thus only finitely many angles are forbidden. Fix any other angle. On the exposed arc select an interior point x that is not on any other carrier or any carrier translated by a relevant nonzero lattice vector. This is possible: noncoincident lines and circles intersect a fixed carrier in at most two points. Shrink a disk about x so that it meets just the exposed arc among these curves. Enlarge R originally so x and that disk lie strictly inside the radius-R ball. If x'+lambda can belong to V for x' in this disk then |lambda|<=2R, so all other summands in the periodized count

    N(x') = sum_(lambda in R_theta Lambda) 1_V(x'+lambda)

are constant on the disk. The lambda=0 summand differs by one on the two open sides of the arc. Hence N is not almost everywhere constant on the torus R^2/(R_theta Lambda), by periodicity and positive area of both sides. On the torus N is integer valued, 0<=N<=q, and its mean is mu=area(V)/delta by tiling. If q<=mu then N=q=mu almost everywhere, contradiction. Thus q>mu, equivalent to (1). No assumption about generic positions of original packing sites was made.

## 2. Quantitative discrepancy for any eligible domain

Independently of the finite-carrier assumption, let V be any bounded measurable eligible region, and let mu=area(V)/delta. For any rotation L of the triangular lattice and dual vector xi in L^* minus {0} (dual convention xi dot lambda in Z), put

    a_V(xi) = delta^(-1) integral_V exp(-2*pi*i xi dot x) dx.

Tiling and the dual convention give this as the corresponding Fourier coefficient of N on the torus, with normalized area. Write q=max one-separated count in V. The nonnegative function q-N has mean q-mu and Fourier coefficient -a_V(xi) at every nonzero dual vector. Consequently

    q-mu >= |a_V(xi)|.                                 (2)

This estimate uses actual attainable integer maximum q; it is valid for every rotation, not only the generic rotations in Section 1. Another independent bound follows from 0<=N<=q, which implies N^2<=qN:

    integral_torus (N-mu)^2 <= mu(q-mu).
    sum_(xi in L^* minus {0}) |a_V(xi)|^2 <= mu(q-mu).  (3)

The latter is Parseval (Bessel suffices for every finite set of frequencies). For mu>0 define

    b(V) = sup over L of max(sup_(xi != 0)|a_V(xi)|,
                             sum_(xi != 0)|a_V(xi)|^2/mu).

Then q>=ceil(mu+b(V)). All terms are finite since q is finite; b(V) is an exact nonnegative bound depending only on the region. It need not be large.

## 3. Apply independently to original faces

Use the inherited original-coordinate contact skeleton G on S, with original optimizer A, diameter D, convex hull K, and original diameter cover number tau. For a nonrhombic open face F (including the exterior), let f_F=|A intersect F| and V_F=F intersect int(K) minus union_{p in S} B(p,1), as in the preceding face-exchange note. Each V_F has boundary contained in finitely many lines (contact segments and hull sides) and circles (unit disks). Hence for every positive-area V_F,

    q_F >= l_F := max(floor(mu_F)+1, ceil(mu_F+b(V_F))),
    mu_F = area(V_F)/delta.

For zero-area V_F use l_F=0 (a finite set of eligible sites can still be nonempty). By the independent face replacements and strict diameter-cover deletion of the preceding note,

    sum_F max(0,l_F-f_F) <= tau-1.                       (4)

Indeed select only faces with positive gain. Each actual face packing of q_F sites in int(K) is separated from other selected faces and from all retained sites as proved there. Remove a diameter cover from the remaining old sites, of size at most tau. If the gain were at least tau, retain exactly n sites, all distances in [1,D), and rescale down if necessary. Contradiction to original global optimality. The independent rotations and translations are legitimate because each face is shielded by the inherited unit edges. No common lattice phase is needed. In particular every collection of faces with positive area and mu_F>=f_F costs at least one unit per face in this budget, even when the area mean equals the original integer population. For a face where mu_F<f_F but b(V_F)>f_F-mu_F, its count also costs at least one. These are genuine strict diameter-shortening tests, not triangle existence in a replacement minimizer.

## 4. Quantitative scope and obstruction

The strict rounding corrects a possible equality case in area-only averaging. The Fourier estimate can improve it for regions whose translation counts fluctuate. However (4) does not prove that any given original near-nonunit matching edge forces a positive face gain. In particular the macroscopic localization can put many such edges in a single large face with a boundary loss larger than the additional discrepancy. Nor do the estimates imply that a replacement triangle was already present in A. A further necessary step is to lower-bound the positive face discrepancy surplus relative to the original off-core counts (or partition a large face into compatible subregions without losing too many sites), or independently exclude the inherited near-rhombus alternative. The unrestricted Erdős 99 statement remains open. No new native checker claim is made.
