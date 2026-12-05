# Generic rotation of two configurations made of concentric regular polygons

Let the positive radial levels of A and B carry regular polygons. Write A_r = r α_r μ_{a_r} and B_s = s β_s μ_{b_s}, where μ_k is the set of unit complex kth roots of unity and α_r, β_s are unit complex numbers. The phases may depend on the radius. The theorem concerns the number of distinct cross lengths after a relative rotation outside the finite signature-collision set.

For the ordered pair (r,s), all signatures have energy r²+s², and their coefficients b·conj(a) run through precisely

    rs (β_s / α_r) μ_{lcm(a_r,b_s)}.

Indeed, μ_i μ_j = μ_{lcm(i,j)} by multiplying roots, or by Bézout in the cyclic group of lcm(i,j)th roots. Distinct unordered pairs of positive radii have disjoint signature sets: the energy r²+s² and coefficient norm rs determine r+s and rs, so they determine the unordered pair, including a diagonal.

For an unordered radial key {r,s}, if only one orientation (r,s) occurs, or if r=s, count that orientation once. The contribution is L=lcm(a_r,b_s). When r≠s and both orientations occur, put

    L = lcm(a_r,b_s),    M = lcm(a_s,b_r),
    α = β_s/α_r,         β = β_r/α_s.

The block has L+M coefficients if (α/β)^lcm(L,M)≠1. Otherwise it has L+M−gcd(L,M). In fact the unit coefficient cosets αμ_L and βμ_M meet iff α/β belongs to μ_L μ_M = μ_lcm(L,M), and a nonempty intersection is a coset of μ_L∩μ_M = μ_gcd(L,M). Summing the block counts gives the exact generic cross cardinality. When A and B exclude the pivot, these cross values all give distinct rare distances outside the additional finite exceptional set excluding static-length collisions. The total rare spectrum may also contain internal lengths.

## Identical templates and characterization of the minimum

For a template paired with a rotated copy of itself, let c_r be its occupancy at radius r. The universal shell lower bound is ∑_{r≤s} max(c_r,c_s). This number is attainable for the given radii and occupancies if and only if every two occupancies are comparable under divisibility.

To prove the necessity, suppose the obtained generic cross cardinality equals the sum. Every individual radial block must then achieve its own lower bound. On a diagonal radius r, let X be the set of unit directions of its c_r sites. Thus |XX⁻¹|=|X|. Fix x₀∈X and put H=X/x₀. Then 1∈H and H⊆HH⁻¹, and the cardinalities are equal. Consequently H=HH⁻¹, so H is closed under division, hence is a finite subgroup of the unit circle. Such a subgroup is μ_{c_r}: by Lagrange every element is a c_rth root, and both sets have c_r elements. Therefore each shell was a regular polygon. Each mixed-radii block contains a coset of μ_lcm(c_r,c_s), forcing lcm(c_r,c_s)≤max(c_r,c_s); equivalently one occupancy divides the other. Sufficiency is given by the common angular origin construction, for which the two orientations have identical coefficients on each unordered radius pair.

More precisely, if the rth circle is oriented by α_r, then its diagonal contributes c_r lengths. A mixed pair contributes L or 2L according as (α_s/α_r)^(2L) equals 1 or differs from 1, where L=lcm(c_r,c_s). This also characterizes the configurations giving equality at a divisible profile: the regular shells must further satisfy the stated phase conditions for all mixed radius pairs. For occupancies that are not mutually comparable under divisibility the strict lower bound on the integral cross cardinality is at least one larger than the shell estimate. The characterization concerns the cross spectrum under generic rotation, independently of possible rare internal lengths.

## A quantitative penalty for incompatible shell sizes in a template and its rotated copy

Let k denote the number of occupied levels and c the largest number of levels whose occupancies are pairwise comparable by divisibility, counting repeated occupancies separately. The generic cross spectrum has at least

    ∑_{r≤s} max(c_r,c_s) + k − c

members for every template, with no regularity assumption on its shells. To see this, mark the irregular shells. Each marked vertex forces a surplus of at least one in its own diagonal block by the equality argument. Form the graph on occupied levels joining two occupancies if neither divides the other. Every edge not incident to a marked vertex joins two regular shells. Its mixed block has at least lcm(c_r,c_s) values, so it forces a surplus of at least one as well. The number of marks plus the number of these remaining edges is at most the total surplus above the basic shell estimate. Selecting every marked vertex and one endpoint of each remaining edge makes a vertex cover of at most that size. The complement of a vertex cover is an independent set, and the largest independent sets have c vertices by the definition of divisibility chains. The surplus is therefore at least k−c. The same inequality for the total rare distances holds after a generic relative rotation, with or without the common pivot, by the existing cross-signature rarity theorem.

A refined expression records larger mixed-block costs. For the actual set C of irregular levels, the excess is at least |C| plus the sum of lcm(c_r,c_s)−max(c_r,c_s) over pairs of unmarked distinct levels. Without further restrictions on C, its minimum equals k−c because a minimum vertex cover leaves no incompatible regular pair. If some levels are already known to be regular, restrict C to the other levels. The resulting minimum can be strictly larger.
