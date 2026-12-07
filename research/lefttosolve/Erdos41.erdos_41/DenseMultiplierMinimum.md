# Exact large-density structural threshold for native multipliers

Let S={k∈[1,K]:kd is a positive difference in the ordinary integer B₃ row A}, with arbitrary positive integer d and no size or diameter cap. Put s=|S|. For every fixed β>2/5, for all sufficiently large K, s≥βK implies that either S consists entirely of odd numbers or

    min S ≥ |S|−1 .

In the nonodd case, each recorded Schur triple a+b=c is disjoint in its three labels from every other recorded Schur triple. In the original row the three true endpoints that realize this relation are disjoint from every other such triangle as well. There is at most one doubly occupied residue class of S modulo its minimum. The O(1) loss of one in the inequality is attained, and the sharp threshold 2/5 cannot be included.

## Retaining prescribed labels after Schur removal

The per-multiplier link bounds in ExtremalNativeMultiplierSpectra.md apply to both addends and sums, uniformly with O(K^(1/3)) links per label. The integer removal theorem gives a sum-free subset B⊂S of size s−o(K). More generally take any prescribed sum-free P⊂S of size o(K^(2/3)). Adjoin P to B, then delete all unprescribed B elements that occur in a Schur triple involving P inside S. The number of deleted elements is O(|P|K^(1/3)), so the result is a sum-free subset of S containing P and of size s−o(K). These assertions are uniform over the choice of rows, strides, and sum-free P satisfying the given size bound.

In the nonodd case choose P to consist of m=min S and any even label of S. They form a sum-free set (possibly a singleton) since a positive native gap and its double cannot both be native. The resulting sum-free subset contains m and an even integer. The classical large sum-free trichotomy (Theorem 2.2 in the reference cited in ExtremalNativeMultiplierSpectra.md) excludes the all-odd and size≤2K/5+1 alternatives. Consequently m≥s−o(K). This gives m>K/3 and, importantly, 3m+2s−2K≫_β K for all sufficiently large K.

## Forbidden native interval and the matching of Schur triples

Every d-residue class of old sites now has physical spacings at least md. No integer g∈[3m,2K−m] can have gd native even when g>K. Indeed g has at least m−1 ordered decompositions into two integers of [m,K]. At most 2(K−m+1−s) are lost on retaining S. At least (3m+2s−2K−3)/2 unordered decompositions remain, tending to infinity. Each must split the unique old edge for gd at an intermediate old site by the B₃ Schur chain law. There are at most 2K/m+1 such sites, a contradiction.

An output c≤K has at most one unordered native split c=a+b. Its possible division points on the unique c-edge lie in a d-grid interval of width c−2m<m. Likewise a fixed addend a cannot be part of two different Schur pairs a+b and a+b'. Their two other edges would meet the old a-edge at opposite ends: b,b'∈[m,K−a] and no two different old sites at these similar distances can lie on the same side of one endpoint. The resulting three-edge chain has native length g=a+b+b' between 3m and 2K−a≤2K−m, ruled out above. There is no doubled pair, and no output can also be an addend, since a sum of three recorded labels exceeds K. Thus the Schur triples are pairwise disjoint as label sets.

They are also disjoint in the actual integer vertices witnessing each triangle. At a hypothetical common vertex take the two triangles' incident short edges from their decompositions, all of length between m and K−m in d-units. At a middle vertex of a triangle its two such edges go in both directions, excluding every other short edge there by minimum spacing. If the common point is external in both triangles, their two neighboring short edges must go in opposite directions for the same reason. Traversing two successive edges of one triangle and the adjacent short edge in the other gives a native g in [3m,2K−m], again impossible.

In the interval [m,K] with K<3m, each residue modulo m contains at most two possible labels, and a duplicate supplies an ordered split x+m∈S. At most one duplicate is possible since m occurs as addend at most once. Thus s≤m+1, proving the exact bound.

A more general finite bound underlying the forbidden interval is worth recording. For any S with m=min S>0, every native positive g≤2K satisfies
    max(0,min(g−2m+1,2K−g+1)) ≤ 2(K−m+1−s)+2(2K/m+1).
The left side counts ordered decompositions in the full interval [m,K]. Charge missing labels or genuine old division points as above. This inequality is finite and does not use any removal theorem.

## Sharpness on cubic-diameter integer rows

The residue classes 1 and 4 modulo 5 in [1,K] form a sum-free set. For K divisible by 5 they give exactly 2K/5 native labels, including evens and the label 1, on a true integer B₃ row of diameter O(K³+dK) by ShortProgressionGapUniversality.md. Thus even the weaker conclusion min S≫K in the nonodd case fails at the transition.

The upper-half extremal profile for even inspection radius 2L with lower addition T={L−1} has s=L and m=L−1. Its single mandatory relation is (L−1)+(L+1)=2L. In the critical construction the true donor gaps on all inspected multiples up to 4K are precisely the prescribed donor labels, and separated components create no further small differences. Thus the same S is realized exactly after extending the inspection radius to any K≥2L with K=O(L), while retaining physical diameter O(K³+dK). By taking L/K→γ one obtains sharp loss one at every limiting density γ∈(2/5,1/2]. At a prescribed γ=1/2 choose even K and L=K/2. These finite statements do not establish a positive cubic lower counting density for one infinite B₃ set.