# Quantitative edit stability for Vega13-colourable sparse halves

Let W be a symmetric measurable kernel with values in [0,1] on an atomless probability space. Fix a measurable colouring by the original thirteen vertices of Vega13 such that W vanishes almost everywhere on every nonedge colour pair, including diagonal pairs. Let w be the vector of thirteen colour masses. Write m(W) for the infimum of one half of the integral of W over S×S, where S has measure 1/2.

For each of the 42 maximal complete cyclic products on the labelled host, write C₀,…,C₄ for its disjoint nonempty classes in cyclic order. Define

    τ = 1 − max_C Σⱼ min(w(Cⱼ),1/5).

If m(W)≥1/50−η, there is a measurable partition into five classes of mass 1/5 such that its complete five-cycle kernel P satisfies the ordered edit bound

    ∫|W−P| ≤ 20η + 11(τ−τ²/2).

In particular, for every ε>0 there is an effectively computable δ>0 such that m(W)≥1/50−δ implies ∫|W−P|≤ε. The same assertion applies to every finite weighted Vega13-colourable graph when atoms may be split to form the five equal parts. The class sizes and both norms in this statement are independent of how many vertices the input graph has.

## Choosing the partition

The equality locus Z in the host probability simplex is exactly the union of the 42 products with each class carrying total mass 1/5. This uses the complete host equality classification at commit 34d7b1dba590b20ecad500757b9942ac235c973e and the explicit product list. Total variation distance from w to Z is τ. For a fixed product, at most min(w(Cⱼ),1/5) mass can stay at its labels in class j. Conversely retain exactly that much in each class, keeping it among the same labels, then distribute all remaining mass to the deficient classes, which are nonempty. This attains the bound. Choose a maximizing product. In the measure space retain those masses in their corresponding classes and partition the remaining mass τ to make five classes Bⱼ of measure 1/5. Atomlessness supplies all required splits.

Let M be the sum over the five unordered consecutive pairs of the missing integrals of 1−W, counting Bⱼ×Bⱼ₊₁ once. Let Fₙ be the sum of integrals of W on the five distinct nonconsecutive class pairs, again counted once, and Fᵢ the sum of one half of its integrals inside the five classes. Write F=Fₙ+Fᵢ. Every positive forbidden pair has at least one endpoint in the reassigned set, up to null sets. Since the kernel is at most one,

    F ≤ [1−(1−τ)²]/2 = τ−τ²/2.

## Averaging ten literal half patterns

Take the five nonconsecutive pairs of classes in the cycle. Select both classes of one pair in full. Of the remaining three classes, exactly two touch just one selected class. Select one of these two with density 1/2. This gives ten patterns of total mass 1/2. For the complete five-cycle kernel each has cost 1/50. Averaging the products of the selection densities gives the following exact coefficients.

| Pair of classes | Mean product |
| --- | --- |
| Consecutive | 1/10 |
| Distinct and nonconsecutive | 3/10 |
| Equal | 9/20 |

For completeness these fractional tests bound the actual infimum over measurable halves. Divide the single partial class into 2n equal measurable pieces and choose n of the pieces uniformly without replacement. Every point is selected with probability 1/2. Two points in distinct pieces have joint probability (n−1)/(2(2n−1)), at most 1/4. Pairs in the same piece have joint probability 1/2. The ordered measure of all such diagonal pieces is (1/5)²/(2n), which tends to zero. Pair contributions involving other classes have exactly their specified expectations. Some actual half costs no more than the mean; let n tend to infinity. Thus

    m(W) ≤ 1/50 − M/10 + (3/10)Fₙ + (9/20)Fᵢ.

In fact this yields the stronger ∫|W−P|=2(M+F)≤20η+8Fₙ+11Fᵢ. The statement follows from the previous bound on F. The finite weighted assertion follows by representing each vertex as an atomless interval of its given mass. The kernel is constant on each pair of vertex intervals, and the restriction of a measurable half to every interval realizes exactly the corresponding feasible selected mass.

The coefficient 20 is optimal even when τ=0. Let P₀ be any balanced complete five-cycle and W=pP₀ with 0≤p<1. The half minimum scales to p/50. Every balanced five-cycle kernel P has total ordered integral 2/5, so ∫|W−P|≥2(1−p)/5, with equality for P=P₀. Thus the best possible edit distance is exactly 20(1/50−m(W)).

## Computing a modulus

For a finite host let m(w) denote the minimum unordered edge cost of a vector satisfying 0≤s≤w and Σs=1/2. One has |m(w)−m(v)|≤TV(w,v)/2. Trim an optimal half to the common capacities, losing d≤TV(w,v), then add mass d within the new capacities. Its new cost is at most its old cost plus d(1/2−d)+d²/2. Interchange w and v to get the two-sided bound. Also m(W)≤m(w), since a feasible host half can be realized inside each measurable colour with the required mass and W is everywhere dominated by the host edge kernel up to null sets.

Here is a terminating rational algorithm, without an assertion of practical running time. Fix a positive rational t. On the grid of probability vectors with denominator q let e=13/(4q). Every host vector lies within e in total variation of a grid point. Round the q-scaled coordinates down, then round up the r largest fractional parts, where r is their integer total. The discarded fractional mass is at most r(13−r)/13 ≤13/4, giving the claim. Use the 42 products to compute exactly τ(v) at each grid point. Among grid points with τ(v)≥t−e find the greatest m(v), say B. Compute each m(v) by filling a mask of vertices and at most one pivot. A mass transfer between two unsaturated coordinates has a nonpositive quadratic coefficient, so repetition at a cheaper endpoint proves that this enumeration attains the minimum. All evaluations are rational.

Increase q, for example through powers of two, until B+e/2<1/50, and set γ(t)=1/50−B−e/2. If the selected grid set is empty then there are no weights at distance at least t, and γ(t)=1 suffices. The algorithm terminates because for e<t/2 the grid selection is contained in the compact set of host weights at distance at least t/2 from Z. If nonempty its maximum is strictly below 1/50 by continuity and the equality classification. Whenever m(w)>1/50−γ(t), the distance to Z is below t. For any ε>0 choose a positive rational t≤ε/22 and take δ=min(ε/40,γ(t)/2). These choices give 20δ+11t≤ε.

The finite modules and the topology certificate establish the host input. The graphon argument here is analytic and uses only atomlessness, boundedness, and the stated measurable colouring.
