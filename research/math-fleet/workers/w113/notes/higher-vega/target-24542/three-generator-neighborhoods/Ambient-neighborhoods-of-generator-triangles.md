# Full sixteen-site neighborhoods of every original generator triangle

Let T be the union of the closed normalized triangles spanned by at most three primitive rays in any one original signed price region of mask 24542. Regard it as a set of probability weights on all 16 physical sites, padding its four absent coordinates by zero. Every probability weighting within total variation distance **2⁻ᴷ of T, with K = 2376**, admits a half of unordered edge mass at most 1/50. Equality holds precisely when its occupied graph is a complete blow-up of a five-cycle with weight 1/5 in each of the five classes. For the three still outstanding whole price regions, this includes full ambient neighborhoods of all 3,996,248,946 original generator triangles, with K = 2375. The perturbation may place mass at every outside site.

For a second conclusion, take a weighting anywhere in one of the 91 complete original price regions, with any number of positive generator coefficients. The entire full sixteen-site total variation neighborhood of radius 2^(−2^4111) about the union of those regions has the same bound and the same equality classification.

The radii are explicit lower bounds. The triangle theorem also applies when a normalized mixture of any number of generators has all but mass 2⁻ᴷ supported on three generators of the same region. Discard the remaining mixture mass and renormalize those three. This changes the weighting in total variation by at most the discarded mass.

## A quantitative separation on a two-dimensional family

Fix three primitive input rays v₀,v₁,v₂ in one region. Any point of their normalized triangle can be written as w = u/T, where u = (1−x−y)v₀+xv₁+yv₂, T = ∑u, x,y ≥ 0 and x+y ≤ 1. This parametrization covers the normalized triangle because multiplying each convex coefficient by the reciprocal of its primitive mass and renormalizing gives the required coefficients on the unnormalized rays. Write H for the largest of the three primitive masses. The lower-dimensional cases follow by repeating a generator.

Call a source weight thin here if every five-tuple of disjoint nonempty vertex classes completely joined on consecutive pairs has at least one class of mass at most 1/6. This condition is a closed finite Boolean combination of linear inequalities 6u(C) ≤ T. For the triangle under consideration, the [exact triangle theorem](../three-generator-cones/Equality-on-original-generator-triangles.md) gives β ≤ 1/50. A thin weight cannot attain equality, since a balanced complete five-cycle has five classes of mass 1/5. For a non-thin weight, the [physical thick-core theorem](https://github.com/tharunekam/math-work/commit/ab193554dc168e53c14ac59281f02310ee8cff73) applies with room to perturb its class masses.

For a real parameter γ ≥ 0 consider the existence of a thin weight in this triangle such that every feasible unnormalized half h of u has 50E(h) ≥ T²−γ. The weight triangle is compact and T ≥ 1, so this condition fails for all sufficiently small γ. Indeed β is continuous, and at γ = 0 equality is excluded by the preceding paragraph. The following height calculation makes that gap explicit for the entire triangle without assuming any lower bound on its two barycentric parameters.

The minimum of E over boxed halves is attained with at most one coordinate strictly between its bounds. Moving two unfinished coordinates oppositely gives an affine or concave quadratic, with some endpoint costing no more. Thus it suffices to check finitely many templates with one pivot j and a set B of fully taken sites. Their two pivot feasibility tests are linear inequalities on T−2u(B) and 2uⱼ−T+2u(B). Their energy test, after multiplying by four, is

$$
50 \sum_{ab\in E(G)} Y_aY_b -4T^2+4\gamma \ge 0,
$$

where Y is the doubled physical half, with the fully used coordinates 2uᵢ and pivot T−2u(B). On this family only the 24 original edges can contribute. All input atoms are integer polynomials of total degree at most two in x,y,γ.

The coefficient one-norm of T is at most 3H. Every 2uᵢ has norm at most 6H. The pivot expression has norm at most 5H because its three values at the parameter corners lie in [−H,H]. The feasibility and class tests also have norm below 20H. Consequently all atoms have coefficient norm at most 43,236H²+4. This bound applies simultaneously to arbitrarily many endpoint and thick-core templates.

## Two exact projection steps

Use the [pairwise Sylvester-minor projection lemma](https://github.com/tharunekam/math-work/blob/b897e8ccf6d84e6bd0a12f475b08273755fbacf3/research/math-fleet/workers/w113/notes/higher-vega/target-22526/Uniform-physical-coordinate-collar.md) first to y and then to x. For input degree D and coefficient norm at most 2^h, one step gives degree at most 2D² and log norm at most 2D(h+log₂(2D²)). Keeping all coefficients and all minors of the truncated pairwise and derivative Sylvester matrices guarantees sign-invariant lifting, including degree drops and coincident or repeated roots.

Set h₀ = ceil(log₂(43,236H²+4)), h₁ = 4(h₀+3), and h₂ = 16(h₁+7). The final univariate norm is at most 2^h₂. A nonzero integer polynomial of coefficient norm N has no positive root below 1/N. Strip its lowest power and bound the sum of the other terms by N times the candidate root. The existential condition therefore has constant truth value on (0,2^(−h₂)). It is false there by compactness. At γ = 2^(−h₂−1) every thin input weight consequently has β(w) < 1/50−γ/(50H²).

## Ambient perturbations

Two probability weightings have half minima differing by at most half their total variation distance. Clip a minimizing half to the new capacities and refill the lost mass. The mass moved is at most the variation distance, and every coordinate of the edge-cost gradient along the transfer segment lies between zero and 1/2. This proves the assertion in both directions.

Put K = h₂+1+ceil(log₂(50H²)). Every thin point has slack exceeding or equal to 2⁻ᴷ, with a strict physical selection at the endpoint comparison. After an arbitrary perturbation of total variation at most 2⁻ᴷ some half still costs strictly below 1/50. At a non-thin point the five class masses exceed 1/6. Each class loses at most the perturbation distance. Since 1/6−19/115 = 1/690 and 2⁻ᴷ is smaller, the same five classes meet the physical thick-core criterion after perturbation. That criterion gives the full equality assertion there.

The [height census](heights-and-radii.json) regenerates the actual primitive rays in all 94 original regions. The largest primitive mass is 300. In the three residual regions the respective maxima are 280, 230 and 230. The same bounds hold after applying physical automorphisms. Run `python3 verify-radius.py` with Node and NumPy to reconstruct all 94 ray lists and the numerical exponents. Discovery tested the rank of the active rows shared by two vertices. The independent replay decides whether their common face has exactly two vertices using all facet incidences.

## Whole neighborhoods of the 91 fully proved regions

For any one of these regions, use its actual linear price inequalities on twelve normalized coordinates and eliminate the last coordinate. There are eleven free variables. The [91-region equality theorem](../zero-fibre/Equality-on-91-original-price-cones.md) excludes a thin weighting with β ≥ 1/50. The signed rows have coefficients bounded in absolute value by 140, directly from the original owner, physical price and failed-extension rows. The nonnegative coordinates and inequality tests remain linear after elimination. Each physical weight and each subset weight now has coefficient norm at most 12, since a subset containing the eliminated coordinate is one minus a sum of complementary free coordinates. The doubled endpoint coordinates have norm at most 25. The same 24 edge terms give coefficient norm at most 50·24·25²+8 < 2²⁰. Use the same energy test with T = 1 and the normalized threshold.

Starting from D₀ = 2 and h₀ = 20, write Dⱼ ≤ 2^dⱼ, with d₀ = 1 and dⱼ₊₁ = 1+2dⱼ. The sum of the first eleven degree exponents is 4,083. The bound hⱼ₊₁ ≤ 4·2^dⱼ hⱼ then gives h₁₁ ≤ 20·2^4105 < 2^4110. The projection interval, continuity argument and thick-core transfer above therefore apply at the smaller stated radius 2^(−2^4111), allowing the harmless factor 50 from the energy normalization. Taking the finite union gives the claimed neighborhood of the complete 91-region set.
