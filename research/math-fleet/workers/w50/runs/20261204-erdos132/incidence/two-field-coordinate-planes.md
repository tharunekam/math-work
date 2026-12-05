# Rare distances in two field-coordinate planes

Let K be a real subfield. A similarity image of K² is the set of complex points z₀+zK(i), where z is a nonzero complex number. Suppose a finite real Euclidean configuration A of n points is contained in the union of two such images. Normalize the one containing more A sites to K², and let λ>0 be the square of the other copy's scale in these coordinates. Put B=A∩K², b=|B|≥n/2. Assume A has a site p outside K². Let ℓ be the largest number of B sites on a line, and h the largest number on a circle (a point circle is allowed).

If λ is in K, there are at least (b−ℓ)/2 rare distances. If λ is outside K, there are at least (b−ℓ−h)/2. Here rare means at least one and at most n unordered pairs in all of A.

1. For a positive distance d with d² outside both K and λK, its edges cannot have both endpoints in either copy. A site lying in both copies has no edge of that distance. Every other site has all its neighbors in the other copy. Three distinct neighbors on the same positive-radius circle would be noncollinear. After normalizing their copy to K², their circumcenter lies in K² by solving the two independent perpendicular bisector equations over K. This would put the original site in the opposite copy. Therefore the distance-d graph has maximum degree two and d is rare whenever realized.

2. There is a K-linear functional L₀ from R to K with L₀(1)=0 and with L₀(p₁) or L₀(p₂) nonzero, since p∉K². Choose the values first on the span of 1 and a coordinate outside K and extend a basis. For any x∈K² with |p−x|² in K, applying L₀ to the distance identity yields 2 L₀(p₁)x₁+2 L₀(p₂)x₂=L₀(|p|²). Thus these sites occupy one real line.

3. If λ∉K, then 1 and λ are linearly independent over K. Separately choose a K-linear functional L₁:R→K with L₁(1)=1 and L₁(λ)=0. When |p−x|²∈λK, applying L₁ gives x₁²+x₂²−2L₁(p₁)x₁−2L₁(p₂)x₂+L₁(|p|²)=0. Completing squares gives a circle, a single point, or the empty set. There is no limitation on the degree or transcendence of λ. If λ∈K, its scalar multiple λK is simply K and this step is unnecessary.

4. All B sites outside the exceptional line and, if necessary, the exceptional circle produce distances with square outside K∪λK. Each such distance accounts for at most two B sites from p by step 1, giving the finite inequalities.

Along any sequence of genuine two-copy configurations with n→∞, liminf R/n≥1/4. To see this, a subsequence with R/n≤1/4−ε would have ℓ+h≥2εn and hence would have a line or a circle containing at least εn A sites. The positive-density line and circle estimates in W50 give R≥n/2−o_ε(n) along that subsequence, contradicting its choice. The same conclusion holds when K, the similarities and λ vary from one configuration to the next. If some configurations fit entirely in one copy, their rare-distance behavior comes from the single-copy case. In particular all unions of two rational similarity planes satisfy divergence: a single copy of Q² has n≤2^R by the dyadic bichromatic-diameter proof, and the remaining terms satisfy the linear result above. The rational conclusion extends to a fixed K with a bipartite unit-distance graph by the same dyadic argument.

The analytic density estimates and proof for a single copy are identified separately. This note gives mathematical deductions and is not a Lean checker receipt.
