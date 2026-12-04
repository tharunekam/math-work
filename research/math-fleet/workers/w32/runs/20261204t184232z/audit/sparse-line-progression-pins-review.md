# Sparse arithmetic progressions on arbitrary planar lines

Let A be n distinct points covered by r finite arithmetic progressions of at most T positions on lines in the plane. Each progression may have its own real base point, direction and step. It is enough that the selected points are subsets of progressions of that index length. Let B be any n distinct real points. For some b∈B the number of different distances from b to A is at least

    n² / [ C n(1+r/√n) + r² exp(C log(2T)/loglog(3T)) ].

In particular for fixed ε,C₀>0, if r≤n^(1/2−ε) and T≤n^C₀, then some b∈B sees Ω_{ε,C₀}(n) distances. If the supporting lines are parallel, the same linear conclusion holds at every pin, whether or not the pin is in B.

**An individual progression pair.** Fix b. On progression i, the squared distance has values (d_i x+a_i)²+c_i², where d_i>0 is its length step, x is an integer index with |x|≤T, and |c_i| is b's perpendicular distance to the supporting line. Suppose c_i²≠c_j². The equality for indices x,y describes a nondegenerate hyperbola; after independent affine changes of coordinates it becomes X²−Y²=C≠0. If it contains at most four index pairs, the needed bound is immediate. Otherwise five distinct index points fix its conic uniquely. Indeed putting u=X+Y≠0 gives X=(u+C/u)/2 and Y=(u−C/u)/2. The restriction of any quadratic is a Laurent polynomial of degrees −2 through 2 on this parameter; five distinct roots force the polynomial to vanish identically and the quadratic to be a multiple of the hyperbola equation. Therefore the integer evaluation minors give an equation

    A₀ x²−B₀ y²+C₁x+D₁y+E=0

with positive integers A₀,B₀ and all coefficients O(T⁸). Its xy coefficient is zero since the unique defining equation has this property. The completed-square identity is

    [B₀(2A₀x+C₁)]² − A₀B₀(2B₀y−D₁)²
        = N = B₀(B₀C₁²−A₀D₁²−4A₀B₀E) ≠ 0.

The nonzero right side follows from nondegeneracy. If A₀B₀ is a square this splits into two integral factors; there are O(τ(|N|)) possible signed factor pairs. Otherwise each index pair gives a distinct w=U+V√(A₀B₀) in the full real quadratic ring of integers with norm N. Its two real embeddings are both ≤T^C in absolute value for an absolute C, with the usual harmless adjustment for small T. There are at most τ(|N|) integral ideals of its absolute norm. In any one such principal ideal, two generators with the prescribed signed norm differ by a norm-one unit. For generators of different absolute magnitude the ratio, after changing sign and taking the larger first embedding, is a unit u>1 with u+u⁻¹ an integer at least 3. Thus u≥(3+√5)/2. Since each embedding magnitude is between T^(−C) and T^C, each possible ideal permits only O(log(2T)) generators, including signs. This proves the uniform exp(O(log(2T)/loglog(3T))) bound on nonmirror index-pair collisions. It is uniform in the real arrangements and in the pin.

**Equal perpendicular distances.** Use L≤r distinct supporting lines and assign each point of A to one containing progression, hence one line; write n_ℓ for the populations. At a pin b, define h_{b,ℓ} as the number of supporting lines at the same perpendicular distance as line ℓ. For each source point assigned to ℓ, at most two points on each of these target lines have its pinned distance. The exceptional ordered-pair energy is at most 2Σ_ℓ n_ℓ h_{b,ℓ}. This argument counts actual points on a line and allows repeated progressions on a supporting line. Parallel distinct lines give h_{b,ℓ}≤2 at every pin.

For three distinct arbitrary lines there are at most four real points equidistant from all three, including common intersections at perpendicular distance zero. Represent a signed distance as u_i·b−c_i with a unit normal. Equating three absolute values gives four sign choices relative to the first. If two directed normals after the sign choices coincide, their distinct parallel lines have unequal signed offsets. Otherwise all three directed unit normals are different and cannot lie on a common affine line, so the two linear equations have at most one solution. Hence, for each fixed ℓ,

    Σ_{b∈B} binom(h_{b,ℓ}−1,2) ≤ 4 binom(L−1,2).

Cauchy–Schwarz applied to (h_{b,ℓ}−2)_+ gives average h_{b,ℓ}≤2+O(L/√n). Average the exceptional energy with the source populations n_ℓ, whose sum is n, to find one pin with O(n(1+r/√n)) exceptional collisions. All nonexceptional progression pairs together contribute at most r² times the uniform per-pair bound, at every pin. Cauchy–Schwarz over the pinned-distance multiplicities yields the stated inequality.

This is an ordinary mathematical proof for the progression-covered family.
