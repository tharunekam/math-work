# Rare distances in sets containing an affine-regular polygon

Let S be a finite set of n distinct plane points. Suppose that S contains the h vertices of an invertible affine image of a regular polygon, whose two singular values A and B satisfy A>B>0. The other points are arbitrary. For h≥8, put k=⌊h/4⌋ and let R be the number of distances attained by between 1 and n unordered pairs of S. Then

    R > (k−1)√(⌈h/4⌉/2) − ⌊n/2⌋ + 1.

In particular, R tends to infinity if h/n^(2/3) tends to infinity. When S is itself the affine polygon, the lower bound is of order h^(3/2), uniformly in A, B and the orientation. If A=B and n=h, the regular polygon directly has ⌊h/2⌋ distances, each occurring on at most h unordered pairs.

## The distance product set

After an isometry the affine map on difference vectors is diagonal, with entries A and B. Put θ=π/h and fix the orientation of the regular polygon. Use the k even cyclic steps 2,4,…,2k. For step s, every chord length is twice sin(sθ) times the stretch of its unoriented unit direction. Its angle before stretching is β+π/2+(2i+s)θ modulo π at start i.

All the chosen steps have the same direction grid. The grid has q=h/gcd(2,h) elements because the residue 2i+s runs over the same coset for all even s. The squared stretch in direction t is B²+(A²−B²)cos²t. Each value arises from at most two distinct directions modulo π. Thus the number b of distinct stretches of the common grid is at least ⌈q/2⌉≥⌈h/4⌉. Every stretch is positive. All k scales occur with every one of these b stretches.

Write a_j=2sin(2jθ), with 1≤j≤k. The sequence is strictly increasing, including the possible last value 2. Its consecutive ratios a_(j+1)/a_j are distinct. Indeed, for 1<j<k, set x=2jθ and t=2θ. The elementary identity

    sin²x − sin(x−t)sin(x+t) = sin²t > 0

shows a_j/a_(j−1) > a_(j+1)/a_j. This proof also covers a sequence of length two, whose one ratio is unique.

## A finite rank inequality for product sets

Let a_1<⋯<a_k and y_1,…,y_b be positive. Suppose the y values are distinct and the successive ratios of the a values are pairwise distinct. Let C be the product set containing all a_j y_v, N its cardinality and M=b(k−1). Rank C increasingly from 0 through N−1.

For each translate y_v record the ordered rank pairs (u,w) of its consecutive products. Each pair satisfies 0≤u<w<N. These M pairs are distinct: the ratio of the two values of C at their specified ranks recovers j, then the first value divided by a_j recovers y_v. Give a pair the nonnegative integer code

    (w−u−1)N+u.

The quotient and remainder upon division by N recover w−u−1 and u, so the codes are distinct. Every code plus one is at most N(w−u). The sum of code-plus-one over M distinct nonnegative integer codes is at least 1+⋯+M. For any fixed y_v the rank differences telescope, giving at most N−1. Consequently

    M(M+1) ≤ 2Nb(N−1).

Since M=b(k−1), b≥1 and k≥2, this implies N>(k−1)√(b/2). Every element of C is a realized distance of S.

## Passing to the full point set

If F distinct distances of S each occur on at least n+1 pairs, then F(n+1)≤n(n−1)/2. For n≥2 this gives F≤⌊n/2⌋−1. Therefore at least N−⌊n/2⌋+1 of the distances in C are rare, proving the stated bound. The argument only uses containment of the affine-regular vertices; the other points need not lie in their convex hull.

For odd h with n=h and A>B, there is a supplementary property. Each of the (h−1)/2 cyclic steps gives at most two edges of any given length, so no distance occurs more than h−1 times. For the circular case A=B, equality of lengths is exactly equality of the smaller cyclic step. Each step gives h edges, except that an even polygon's antipodal step gives h/2.

The pinned Lean source at 23b92ab9cf381fb1732fe48fc2a401bcfdfb2c27 states the exact affine chord formula, angular residue test and odd/even fixed-step bounds. The bounds in this note additionally require the rank inequality and the product-set passage above. This note treats the specified family of point sets rather than the unrestricted conjecture.
