# Independently varying high block densities preserve the full weighted quotient minimum

Let F be a finite simple graph with positive site masses w_i of sum one and a selection quota 0<q<1. Give each allowed pair e=ij a fixed positive edge cost c_e. Replace vertex i by an independent fibre of mass w_i. Between i and j, a [0,1]-valued kernel is biregular at relative density p_e if almost every point in i has degree p_e w_j into j and conversely. The densities on different edges may vary independently. Denote by β the least unordered weighted edge cost in a q-selector, and put

    P={x : 0≤x_i≤w_i, Σx_i=q},   Q_p(x)=Σ_{ij∈E} c_ij p_ij x_i x_j,
    b(p)=min_{x∈P} Q_p(x).

**Theorem.** There is a number ε>0 depending only on F,w,c,q such that β=b(p) for every such realization whenever all p_e≥1−ε. In particular, throughout an entire neighborhood of the complete weighted host the common exact value is a concave piecewise-linear function of the independently chosen densities. Its linear formulas come from the physical endpoints of P. No graph regularity between different neighboring fibres is required.

There is also a defect bound for arbitrary block kernels of the same respective mean densities. In unit probability coordinates on block e, let r_e and s_e be the two actual degree functions, of common mean p_e, and put

    η = (1/2) Σ_e c_e w_i w_j (‖r_e−p_e‖₁+‖s_e−p_e‖₁).

In the same neighborhood of complete densities one always has b(p)−η≤β≤b(p). The upper bound holds for every density vector and every fine structure. The claims include measurable selectors in atomless graphons and mass-splittable finite weighted fibres.

## The exact block lower bound

For proportions a,b selected from a biregular block of density p, its normalized contribution is at least

    L_p(a,b)=max{0, a(b−1+p), b(a−1+p), p(a+b−1)}.

These four inequalities follow from the row, column, and complement rectangles. They can be attained simultaneously on all allowed pairs by splitting each fibre into its selected and remaining parts once and choosing a constant kernel in each of the four rectangles of each edge, as proved in Fixed-host-biregular-threshold.md. Thus it suffices to bound the sum of these functions from below. An endpoint minimizes Q_p on P since varying two partial coordinates by opposite amounts gives a concave quadratic. Take that endpoint and select each full fibre and the specified proportion of its single partial fibre. Fractional constant selection yields energy b(p) by the actual edge totals alone. For a measurable set of the specified mass choose the cheapest points in the single partial fibre relative to the selected full fibres. Its average cost is no larger than the constant-proportion cost. This proves the universal upper bound and the endpoint representation of b.

## Tangent geometry at a minimizing quotient

Let z be any minimizer for p_e=1 and set Q=Q_1. Write H,L,I for full, empty, and strictly partial coordinates of z. Put D_i=Σ_{j∼i}c_ij z_j. For some λ one has D_i≤λ on H, D_i≥λ on L and D_i=λ on I. Let T consist of the strictly separated coordinates in H∪L and label the remaining H and L coordinates neutral. If T is occupied, let κ=min_{i∈T}|D_i−λ|. For i able to lose mass and j able to gain it, transferring t changes Q by

    t(D_j−D_i)−c_ij t²,

where c_ij=0 on nonedges. Hence I is independent, each neighbor outside I of a site in I is strict, and distinct neutral full and neutral empty sites are nonadjacent. These implications hold also when the minimizer has no partial coordinates.

Define the tangent affine function at z for the actual density vector, T_p(x)=Q_p(z)+∇Q_p(z)·(x−z). Let C=max_i Σ_{j∼i}c_ij; the edgeless case is immediate. Write ε=max_e(1−p_e). For x∈P with ‖x−z‖∞≤r and s=Σ_{i∈T}|x_i−z_i|, the full rectangle lower function is at least

    T_p(x) − C(ε+r)s.                                       (1)

Indeed full–full and empty–empty pairs directly dominate their affine term by nonnegativity of their complementary or selected rectangle. For full i and empty j the possible loss below the affine term is at most (w_i−x_i)x_j, at most r times the absolute deviation at a strict endpoint. A full i adjacent to partial j is strict; deleting the missing (w_i−x_i) portion gives loss at most (w_i−x_i)[(1−p_ij)z_j+|x_j−z_j|]. An empty i adjacent to partial j is likewise strict; its loss is at most x_i[(1−p_ij)(w_j−z_j)+|x_j−z_j|]. Multiply each by c_ij and sum its charge at a strict endpoint to obtain (1).

## Neutral redistribution for unequal densities

Restore all coordinates of T to z. The net quota discrepancy has magnitude at most s. It can be canceled by moving the remaining coordinates toward their original z values with total absolute movement equal to this discrepancy: their total signed displacement was exactly the required amount after the strict reset, and canceling the displacements of its sign suffices. Write y for the resulting point. Then y∈P, y_T=z_T, ‖x−y‖₁≤2s and ‖y−z‖∞≤r. Since D_i=λ everywhere else, D·(x−y)≥κs. The change of the gradient caused by independent p_e is bounded coordinatewise by Cε. Consequently

    T_p(x) ≥ T_p(y)+(κ−2Cε)s.                               (2)

When T is empty set y=x and omit κ.

The following feasible coupled rounding shows T_p(y)≥b(p) for every density vector, regardless of the relative edge costs. Take r small enough that |V|r≤min_i w_i. On neutral full sites let ℓ_i=w_i−y_i and Λ=Σℓ_i. Move all Λ missing mass onto one neutral full site i chosen with probability ℓ_i/Λ. Every other full site is saturated. On neutral empty sites let g_j=y_j and G=Σg_j. Put all G selected mass onto one neutral empty site j chosen with probability g_j/G. All other empty sites remain empty. Omit a random choice of total mass zero and leave the partial sites at y. The random vector Y belongs to P in every outcome, and E Y=y.

On every outcome the sites with Y_i≠z_i form an independent set: at most one neutral full, at most one neutral empty, and sites in I. The three structural conclusions for minimizing z exclude every edge between those different kinds of sites. Therefore **Q_p(Y)=T_p(Y) exactly**. Taking expectations gives T_p(y)≥b(p), as required.

Combining (1) and (2), choose r,ε small enough at z that κ≥C(r+3ε) if T is nonempty. Every selector in this neighborhood then costs at least b(p). If T is empty no strict-edge losses occur and the rounding alone suffices. A finite collection of these open neighborhoods covers the compact minimizer set of Q. On their compact complement Q exceeds its minimum by a fixed positive amount, and the rectangle lower function converges uniformly to Q as all p_e tend to one. Indeed the total missing weighted mass is at most εΣ_e c_e w_i w_j. Since b(p)≤min_P Q, this proves the global conclusion after taking a common neighborhood size for the densities.

## Marginal defects

For actual selector proportions a,b in an arbitrary block, the selected rows have total degree at least pa−‖r−p‖₁/2, and likewise for columns, by their fixed means. The row and column capacity arguments giving L_p each lose at most the corresponding defect. The complement expression can lose their sum. Every lower bound is therefore at least its ideal counterpart minus (‖r−p‖₁+‖s−p‖₁)/2. Integrate over all blocks, using their site masses and costs. This proves β≥b(p)−η from the established heterogeneous rectangular minimum, including zero raw marginal defects as an exact specialization.

The companion exact checker tests all binary 3-by-3 incidence matrices and actual subrectangles for the marginal-defect bound. It also checks the feasible neutral-site redistribution and its exact heterogeneous tangent identity, and all four-site graph types with independently varying dense edges on a rational physical grid.
