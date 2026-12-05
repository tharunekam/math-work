# Diffuse near-unit triples at inverse-linear tolerance

There are absolute constants γ,a,b,C>0, three fixed disjoint open disks of positive radius in the real plane, and, for every sufficiently large integer m, sets of m points from each disk with the following properties. Write P_m for the union of the 3m sites.

* There is a family of at least a m² triples, one site from each disk, whose circumradii lie in [1−γ/m,1+γ/m]. Every pair of sites occurs in at most one selected triple. The selected circumcircles are distinct. Every participating site has degree at least b m; at least a m sites participate in each disk, after decreasing a if needed.
* The empirical probability measure of all m sites in each disk converges weakly to its uniform area measure. The samples can be chosen in general position: no three sites are collinear, no four are concyclic, and no three lie on an exact unit circle.
* For every fixed K>0, all sufficiently large m in the same sequence have at most 7 log(m)/log(log(m)) sites in **any** annulus of radius 1 and half-width K/m. The same assertion holds for an annulus centered on a selected circumcircle, with its nearly unit radius, by increasing K by γ.
* Let H_h(P_m) count unordered triples of distinct labels whose three sites all belong to some single annulus of radius 1 and half-width h. This counts triples from all roles, with no separation or conditioning assumption on their positions. Simultaneously for every 0<η≤1,

      H_(η/m)(P_m) ≤ C η m² + C m^(3/2).

  Consequently, if every site is moved by at most η/m, the resulting set determines at most this many exact unit circles containing at least three distinct image sites. Any sequence of joint perturbations moving all sites by o(1/m) yields o(m²) such circles. Conversely, to obtain at least ρ m² exact circles for any fixed ρ>0, the maximum displacement must be at least c(ρ)/m for all sufficiently large m. Constants depend only on the chosen fixed disks, apart from this dependence on ρ.

These statements concern the selected hypergraph and its small perturbations. The positive-density claim uses a tolerance of order 1/m; the bound on exact circles concerns smaller perturbations of these particular point sets. The unrestricted exact Erdős 104 estimate for all point sets remains open.

## Circumradius near an equilateral triangle

Take the disk centers v_A,v_B,v_D to be the three vertices of an equilateral triangle on the unit circle centered at the origin. In a neighborhood of this ordered reference triangle, the circumcenter Z and circumradius R are smooth functions of the three vertices: the center solves a nonsingular two-by-two system for the perpendicular bisectors, and the common radius is positive. At the reference triangle, move one vertex in its own outward unit radial direction. Differentiate the three identities |p_i−Z|²=R² and sum. Since the three unit vectors sum to zero, the derivative of R in this direction is 1/3, for each choice of the moving vertex.

Fix a sufficiently small common disk radius d>0, so that all cross-role triangles in the product of the closed disks are noncollinear and each of these three fixed radial directional derivatives throughout the product lies in [1/4,1/2]. Independently sample m points from uniform area measure in each disk. For any cross-role triple and any two fixed vertices, slice the remaining disk parallel to its fixed radial direction. On each chord the preimage of [1−τ,1+τ] has length at most 8τ by monotonicity. Integrating over chords bounds the conditional probability by C₀τ uniformly in the other two vertices.

There are constants c₀,τ₀>0 for which the *unconditional* probability is at least c₀τ whenever 0<τ≤τ₀. Keep the first two vertices in small concentric subdisks of positive relative area. For the third, restrict to slices with transverse coordinate in a fixed sufficiently small interval about its disk center. By continuity these choices ensure that R at radial coordinate zero differs from 1 by less than d/32. The entire interval from −d/4 to d/4 is in each such chord. The derivative lower bound ensures its R-values cover [1−d/32,1+d/32]. The derivative upper bound ensures the preimage of [1−τ,1+τ] on it has length at least 4τ when τ≤d/32. Integration over the restricted choices gives the asserted lower bound.

## Selecting many triples with no repeated pair

Let T count cross-role triples within the radius tolerance and Y count unordered pairs of distinct such triples sharing two labels. There are at most 3m⁴ choices for the latter before imposing eligibility. Conditional on the shared pair, the remaining two vertices are independent and each passes with probability at most C₀τ. Thus

    E T ≥ c₀ τ m³,                    E Y ≤ C₁ τ² m⁴.

The indicators of disjoint triples are independent. Two triples sharing just one label are conditionally independent given that vertex, and each conditional probability is at most C₀τ by averaging the two-fixed-vertices estimate. The same joint O(τ²) bound holds for two shared labels. Counting overlaps and diagonal terms gives

    Var(T) ≤ C₂ [m³τ+(m⁵+m⁴)τ²].

Choose a fixed positive γ≤min(1,τ₀,c₀/(32C₁)) and put τ=γ/m. Chebyshev gives T≥(c₀γ/2)m² with probability tending to one. Markov gives Y≤(c₀γ/4)m² with probability at least 7/8. From a realization of both events discard one endpoint from every conflicting pair, taking the union of the chosen endpoints. This costs at most Y triples and leaves a family of size at least A m² for A=c₀γ/4.

Repeatedly discard a site of positive degree less than (A/6)m together with its remaining incident triples, until there are no such sites. There are at most 3m site removals, so at least (A/2)m² edges survive. Each participating site has degree at least (A/6)m. Its degree is at most m because pairing it with a site in a specified different role can give only one retained triple. Hence each role has at least (A/2)m participating sites. As all samples have densities, collinear triples and concyclic quadruples have probability zero. Likewise a fixed pair of distinct sites allows at most two exact unit-circle centers, so its independent third site has zero probability to form an exact unit triple. These facts give general position and distinct selected circumcircles.

## A uniform bound for triples near any exact unit circle

All sampled sites lie in a fixed bounded region and have independent densities bounded by an absolute constant. For 0<h≤1/4, an annulus of radius 1 and half-width 2h has area O(h). If three sites lie in a common h-annulus, its center is in a fixed bounded disk. Moving the center to its nearest point on an h-spaced square lattice puts all three in a 2h-annulus. There are O(h⁻²) relevant lattice centers. For each fixed one, the joint probability is O(h³). Therefore each specified triple of distinct site labels is counted in H_h with probability at most C₃h, even if it uses just one or two roles.

A version uniform in *one fixed site x* gives the same bound C₄h. The relevant lattice centers now belong to the 2h-annulus about x; disjoint h-squares around them lie inside a 3h-annulus, so there are O(1/h) possibilities. Each must capture both remaining independent sites with probability O(h²). For two triples sharing one site this bound and conditional independence give O(h²) joint probability. For triples sharing two sites use the unconditional O(h) bound for just one triple. Consequently

    E H_h ≤ C₅ m³h,              Var(H_h) ≤ C₆(m³h+m⁴h+m⁵h²).

For h_j=2^(−j)/m, j=0,1,..., the variance is at most C₇m³ 2^(−j). Chebyshev and the union bound over this infinite countable sequence show that, except on an event of probability at most 2C₇/B², all these variables are at most their own expectations plus Bm^(3/2). Fix B so this failure probability is at most 1/8. For 2^(−j−1)<η≤2^(−j), monotonicity now gives the stated uniform estimate, including all choices of η depending on the random outcome or on m.

If a perturbation of maximum displacement h creates a unit circle containing three distinct image sites, the corresponding three original labels are counted in H_h. Distinct circles cannot use the same label triple: three distinct points of a unit circle determine its unique circumcircle. Choosing one triple per circle proves the perturbation assertion, allowing collisions elsewhere among the moved labels.

The estimate also allows arbitrary outliers. If all but t sites move by at most η/m, and those t move any distance, at most 3mt additional rich exact circles need be counted. Indeed, through any one of the exceptional images there are at most 3m−1 qualifying circles. Each such circle supplies at least two other incident images, and each other image lies together with the chosen one on at most two unit circles. Summing over the t exceptional images proves the bound. In particular the conclusion o(m²) survives unrestricted moves of o(m) sites alongside o(1/m) moves of all the others.

## Spatial spread and shell occupancy

Weak convergence in each disk holds in probability for the independent area samples. For example, partition a fixed enclosing square into cells of mesh of order m^(−1/8), with O(m^(1/4)) cells in total. By the binomial variance bound and Cauchy–Schwarz the expected sum of absolute empirical cell-mass errors is at most √(number of cells / m), which is O(m^(−3/8)). Combining this with the mesh diameter controls integrals of every function of supremum norm and Lipschitz constant at most one. By Markov, their simultaneous discrepancy tends to zero in probability at a deterministic rate. This applies to the raw point sets; the edge pruning does not remove sites from P_m.

For the occupancy conclusion, use a lattice of mesh 1/m in the bounded region of possible centers. There are O(m²) relevant centers. Write K_m=log(log(m)) for large m. A fixed annulus of half-width (K_m+1)/m contains at most C₈K_m sites in expectation by the uniform density bound. For L=ceil(6 log(m)/log(log(m))), independence and the usual binomial tail estimate bound its probability of containing at least L sites by (eC₈K_m/L)^L=m^(−6+o(1)). The union bound over lattice centers is o(1). Rounding any actual center to this lattice proves the simultaneous claim for width K_m/m and hence eventually for every fixed K on the same sequence.

The spread, shell occupancy and lower-tail event for T each have failure probability tending to zero; the two remaining exceptional probabilities are at most 1/8 each. Thus for every sufficiently large m there exists a single realization satisfying all the conclusions together. Choose one for each m. This construction does not use a numerical search or a claim of a Lean verification.
