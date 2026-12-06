# Sparse halves around the 59 remaining whole-simplex obstruction points

For every one of the 59 previously recorded rational obstruction points we give an exact sparse half and an explicit positive ℓ¹ radius throughout which a sparse half exists for every feasible weighting. A second radius gives a closed neighborhood disjoint from all four symmetry images of all 947 complete donor simplices. The smaller of the two radii ranges from 1/224064 at root 657 to 2/275 at root 648. The radii for sparse-half existence alone range from approximately 0.012468 to 0.038449.

These points and their simplex coordinates come from [the 947-region certificate](../symmetry-947/README.md). This covers a neighborhood of a point in each specified simplex. The whole-donor comparison uses the 947-simplex baseline. Subsequent exact covers of 136, 159 and 529 increased the computational count to 950. [Later three-region certificates](https://github.com/tharunekam/math-work/commit/d2605c41150995ce2d83714b35dcac001aec500d). Earlier proper policy leaves contain 56 of the 59 centers under the allowed symmetries. A separate exact screening found no such leaf at the specified points of 47, 154 and 512 among the available original partial trees. The exclusion in this packet concerns the 947 complete simplices and their images.

## Stability of the minimum

Let w be a nonnegative vertex weighting with total mass one. A half is a vector y satisfying 0≤y≤w and Σy=1/2. For the symmetric zero-diagonal adjacency matrix A let Q(y)=yᵀAy, so each unordered edge contributes twice. Write f(w) for the minimum of Q on the feasible halves. Then

**|f(w)−f(v)| ≤ ½‖w−v‖₁.**

Take an optimal y for w and clip it to z=min(y,v) coordinatewise. Its missing mass a is at most Σ(wᵢ−vᵢ)₊=½‖w−v‖₁. Extend z to a half y′≤v by distributing a in the unused capacity. There is enough room since v has total mass one. The decreases from y to y′ and the increases have equal total mass, each at most a. Each coordinate of A(y+y′) is in [0,1]. The identity Q(y′)−Q(y)=(y′−y)ᵀA(y+y′) therefore bounds its absolute value by a. This proves f(v)≤f(w)+a, and interchanging v and w gives the assertion.

At a center with minimum f(w)<1/25, any feasible v at ℓ¹ distance at most 2(1/25−f(w)) has a sparse half. All 59 inequalities at the centers are strict.

The earlier W160 Lean source already provides feasible-half clipping and filling in its real-valued transport argument. The direct proof above packages the resulting normalized stability estimate and the 59 quantitative certificates. [Earlier W160 transport source](https://github.com/tharunekam/math-work/blob/fd0c2ae1484a56fde8df752d56540048f8eb9a5e/research/math-fleet/workers/w160/vega16/RobustHalf.lean).

## An exact minimum at a rational point

An optimal half can be taken with at most one coordinate strictly between zero and its cap. When i,j are two such coordinates, transfer mass t from one to the other while preserving feasibility. The quadratic coefficient in Q is −2Aᵢⱼ≤0. A minimum on this interval is attained at one of its endpoints, where at least one of the two coordinates reaches a bound. Repeat until at most one partial coordinate remains.

[verify.mjs](verify.mjs) enumerates these cases by a saturated mask and a possible partial pivot. It uses integer arithmetic for all costs after scaling, checks the explicit minimizing half and records the exact optimal value. Across the 59 centers it evaluates 73,354 feasible mask-and-pivot representations, including repeated representations for halves with no partial coordinate.

## A certified neighborhood outside the whole donors

For each graph symmetry P and whole donor K, the verifier finds an integer row b nonnegative on every vertex of K with b·Pw<0. This nonnegativity is checked directly on the original simplex vertices. For ‖v−w‖₁≤−(b·Pw)/(2‖b‖∞), we have b·Pv≤(b·Pw)/2<0, so Pv lies outside K. Choose the best such row for each donor and symmetry, and then take the smallest resulting certified radius across them. The output also bounds that radius by the sparse-half existence radius. The report checks exactly 59×947×4=223,492 transformed donor comparisons. The balls are relative to normalized feasible weightings, and their intersections with the specified original simplex have positive relative volume because every center has positive barycentric coordinates.

Run `node verify.mjs` in this directory. It consumes the earlier polytope, triangulation, facet forms, four automorphisms and 59 witness weights. It compares its output with [verified.json](verified.json). The exact exported function was independently executed in V8. These certificates have no new native Lean acceptance.
