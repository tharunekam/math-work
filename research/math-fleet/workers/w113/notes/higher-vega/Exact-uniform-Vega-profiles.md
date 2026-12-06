# The full induced-edge profile and exact uniform half minima of every original Vega graph

Let Υᵢ⁰⁰ have index i≥2, n=3i−1 core vertices and eight exterior vertices, in the original order. For every i≥3 its minimum unordered half energy at the uniform probability weighting is exactly

    (i²+23+1_{i even}) / [8(3i+7)²].

At i=2 the value is 3/169. In particular these minima tend to 1/72. For even i=2m≥4, the least actual edge counts on respectively floor((3i+7)/2) and ceil((3i+7)/2) vertices are m(m−1)/2+3 and m(m+1)/2+3. For i=2 the two counts are 2 and 4. Odd i gives even graph order, so the integral half is already given by the displayed formula multiplied by its squared order.

There is also an exact formula for *every* integral subset size at every index, and an exact algorithm for every real target mass when the core vertices share a common capacity and all eight exterior capacities are arbitrary. The number of arithmetic operations in this algorithm can be bounded independently of i. All outputs are unnormalized until divided by the square of total capacity.

## Rearrangement on the finite core

The core is the cycle of n positions with an edge at cyclic difference i through 2i−1. Its adjacency indicator is nondecreasing in circular distance. Among all selections of k entire unit vertices, a consecutive interval minimizes the number of edges. The same holds for a selection of real total mass y from unit capacities, using floor(y) consecutive full vertices and its remaining fractional part at either end.

Here are details of the rearrangement. Pair positions by any reflection of the regular n-gon. Choose one of the two closed half-circles bounded by its axis. Within each nontrivial orbit put the larger selected value in that half-circle and the smaller in the reflected half. If u,v belong to the chosen half-circle, their mutual circular distance is at most that of u and the reflection of v. For angles θ,φ in [0,π] measured from one endpoint of the axis, this follows from cos(θ−φ)−cos(θ+φ)=2sin θ sin φ≥0. Sorting the two pairs on this side increases the sum of the two same-side products and decreases the sum of the two opposite-side products by the same amount. Since opposite-side edge indicators are weakly larger, the total unordered edge energy cannot increase. Interactions within an orbit or with a fixed point of the reflection are unchanged.

Choose a reference point with distinct distances to all grid positions. If any nearer position has smaller selected value than a farther position, use the reflection swapping them and polarize toward the reference point. The strictly distance-decreasing linear potential, for example the sum of selected values times cosine of their distance in radians to the reference point, strictly increases. There are only finitely many permutations of the given values. Thus the procedure terminates with all values ordered by distance. For a box with prescribed sum the minimum is attained with at most one fractional coordinate: transfer mass between any two fractional coordinates and move to a cheaper endpoint of the resulting concave quadratic. Sorting such a selection produces the asserted interval with its possible boundary fraction. The argument applies to all n and uses the ordinary circular order of the registered core.

Set J(t)=t₊(t₊+1)/2 for integral t. The unnormalized core edge profile is

    Fᵢ(k)=J(k−i)−J(k−2i),       0≤k≤n.

For a consecutive interval one counts ordered-position differences d=i,…,2i−1 once for the unordered edge, obtaining Σ_d(k−d)₊. Extend Fᵢ linearly between consecutive integers. With uniform core capacity c>0 and core mass K the least energy is c²Fᵢ(K/c).

## Adding every exterior configuration exactly

Fix the selected exterior masses z₀,…,z₇. Let K be the desired total selected mass minus Σz. The three core blocks have sizes n₀=n₁=i, n₂=i−1. A selected unit of mass in block j pays exterior cross cost pⱼ=zⱼ+zⱼ₊₃. Sort the three blocks in nondecreasing order of pⱼ and fill their capacities in this order until K is reached, obtaining selected block totals kⱼ. If K lies in [0,nc], the exact conditional minimum is

    E_ext(z) + Σⱼ pⱼ kⱼ + c²Fᵢ(K/c),
    E_ext(z)=Σ_{j=0}⁵ zⱼ(z_{j+1 mod 6}+z_{6+(j mod 2)})+z₆ z₇.

This expression supplies lower bounds separately for the core edges and the exterior cross edges. They are attained together. The blocks A,B,C are three contiguous arcs in cyclic order. If there is a partially filled block, fill it from the side touching the currently full block or blocks. With no full block choose either end. Every resulting selection is a consecutive core arc with at most one partially filled endpoint, and it attains the cheapest block totals. Zero core capacity is handled by K=0.

In particular the exact *unweighted* minimum number of edges on h vertices is the minimum of this formula over the 256 binary exterior selections with 0≤h−Σz≤n, using c=1. This finite formula gives the entire induced-edge profile in constant time per subset size.

For arbitrary nonnegative exterior capacities w₀,…,w₇ and a real mass, take an endpoint minimizer in the whole graph by the same concave transfer argument. Either every exterior selection is zero or its full capacity, or there is a single possibly partial exterior pivot p and the core uses k full vertices. Enumerate the entirely full exterior subset S disjoint from p. For each feasible k the pivot mass is the target minus Σ_{j∈S}wⱼ−ck. The conditional formula is exact for each configuration.

One can minimize over k without searching up to n. Its feasible interval is cut at the possible cumulative block sizes 0,i−1,i,2i−1,2i,n, and where the moving pivot block price crosses either fixed block price. The integer core formula changes polynomial at i and 2i, already in the list. On each resulting interval the cost is quadratic in k: the exterior cost is affine, each sorted block mass is affine or constant, and the prices are affine. At integer points evaluate the two boundary integers and, in the convex case, the integers next to the stationary point. The supplied implementation uses exact rational arithmetic and three consecutive differences to recover the quadratic on an interval. This proves the exact cost algorithm even for an index given in binary. The bit lengths of the inputs still enter the cost of each arithmetic operation.

## Uniform half evaluation

At all-unit capacities a vertex of the half polytope has either binary exterior selections or a single half-unit exterior pivot, the latter only at odd graph order. The exact integral floor/ceiling problem uses binary exterior selections alone. The checker evaluates the 256 or 1,280 possible exterior profiles at each small index.

For i≥11, under every profile in these three problems, the selected core mass falls between the largest core block size and the sum of the two smallest sizes. It is between i and 2i−1. The cheapest block is filled and the second block supplies the remaining mass. For each fixed exterior profile and parity of i, the conditional cost is consequently a quadratic polynomial in i with the same leading coefficient 1/8. The core mass is (3i+constant)/2, so the fractional interpolation term is constant on the parity class. All exterior and cross terms have degree at most one. Subtracting the claimed answer therefore gives an affine difference on each parity class. The exact verifier checks its intercept and its two-index slope for every profile. All differences start nonnegative and all slopes are nonnegative. Each parity class and target has three profiles whose differences vanish identically. The remaining finite indices 2 through 10 are evaluated directly. This is a finite proof for every index.

For i≥3 the fractional half is attained by selecting both poles, one opposite pair of ring vertices, and half of the core on a consecutive arc of the two unattached core blocks. Choosing the pair attached to C always works, since A and B have total length 2i. The exterior contributes three edges. For integral floor/ceiling halves use the same exterior profile and the corresponding rounded core mass when it gives the stated minimum.
