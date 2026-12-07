# Transferring a sparse half between nearby capacities

Let w,w′ be probability weights on the same finite triangle-free graph. Assume a physical half at w has unordered edge energy at most b≤1/50. Write d for total variation distance. If the independence ratio of w′ is at most 2/5, there is a half at w′ of energy at most
\[
 b+(2/5-4b)d .
\]
A sharper finite-distance estimate is available when d≤1/100:
\[
 \beta(w')\le \frac{1-2d}{1+2d}\left(b+\frac25d\right)+\frac{d^2}{4}.
\]
If the independence ratio is at least 2/5, Razborov's sparse-half theorem gives the target 1/50 directly. Thus whenever either displayed upper bound is at most 1/50, the target follows for all w′, with no independence or minimum degree restriction on the input.

## Proof

Write E(x)=xᵀAx/2 and let x be the certified half. Clip each coordinate to yᵢ=min(xᵢ,w′ᵢ), losing mass m≤d and at most one half. Put u=w′−y, so y and u have masses 1/2−m and 1/2+m. The physical selector y+t u has mass one half for t=m/(1/2+m). Every physical neighbourhood is independent; in the indicated independence range the sum of weighted degrees over y is at most (2/5)(1/2−m). This is exactly the assertion that yᵀA u≤(2/5)(1/2−m)−2E(y).

The weighted Mantel inequality gives E(u)≤(1/2+m)²/4. For completeness, if z has mass s, the neighbourhoods of adjacent sites are disjoint, so the sum of their z-degrees is at most s. Summing this fact over edges weighted by zᵢzⱼ gives Σᵢzᵢdᵢ²≤s E(z). Weighted Cauchy–Schwarz now gives 4E(z)²≤s²E(z). This includes the zero-energy case.

Expand E(y+tu) and use t≤1/2 and E(y)≤b. The result is
\[
 E(y+tu)\le B_b(m)=\frac{1-2m}{1+2m}(b+2m/5)+m^2/4.
\]
Subtract b+(2/5−4b)m. The difference is m² times [1/4+(8b−8/5)/(1+2m)], which is nonpositive throughout 0≤m≤1/2 and 0≤b≤1/50. The linear estimate follows because its slope is positive. When m≤1/100 differentiation gives
\[
 B_b'(m)=\tfrac25\tfrac{1-2m}{1+2m}-\tfrac{4(b+2m/5)}{(1+2m)^2}+m/2\ge \tfrac25\tfrac{49}{51}-4(1/50+1/250)>0,
\]
which allows m to be replaced by d in the sharper local estimate.

## Consequences for the full sixteen-site graph

Every weighting within total variation **1/641** of any of the 575,128 [certified closed segments](Physical-seed-geometry.md), and every weighting within **1/186** of any of their 1,072 original reference points, has a physical half of unordered energy at most 1/50. Indeed the segment cap is 39/2000 and the uniform point cap is 182727088378752/10000000200000001. Direct substitution in B gives strict inequalities in both cases. For the 670-generator convex hull in the same reference the linear estimate gives the radius 11712971957/3200046787887828 about the entire fifteen-dimensional hull. These are statements about actual probability capacities and also pull back under weight-preserving graph homomorphisms.

The [independent integer replay](verify_capacity_transfer.mjs) checks both stated reciprocal radii and the rational radii from the linear estimate.
