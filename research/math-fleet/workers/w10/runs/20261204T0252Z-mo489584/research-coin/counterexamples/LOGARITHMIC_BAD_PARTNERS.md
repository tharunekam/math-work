# A logarithmic bound for signed rank-two bad-partner sets

Assume unique shortest representations, upper Banach density zero for the rank sublevel A₂, and at most two increasing pairs of denominations at every prescribed positive difference. Let u be a negative integer or a positive integer with f(u) ≥ 2. Write T₂(u) for the denominations s with u+s nonnegative of rank at most two. The signed subset-augmentation lemma gives u+sum(F) in A₂ for every finite, nonempty F contained in T₂(u).

**Theorem.** Uniformly in u and integer X ≥ 2, the set T₂(u)∩[1,X] has O(log X) elements. The same proof bounds its cardinality in an interval of length X by O(log X), uniformly in the interval location.

Reserve its six smallest elements x₁<…<x₆. Any three pairwise disjoint, nonempty subsets E₁,E₂,E₃ of the remaining elements cannot have equal sum d. Indeed each reserved xᵢ is smaller than d. All six totals u+xᵢ belong to A₂. At most one is zero and at most two are positive denominations, since the increasing pair formed by xᵢ and u+xᵢ has fixed positive difference |u|. At least three give positive rank-two starting rows in distinct residue classes modulo d. Every element s of the union E belongs to the bad-partner set of each such row P, by applying signed subset augmentation to {xᵢ,s}.

There are at most two positive integers Q for which Q+d and Q+2d are both denominations. Choose a starting row whose residue modulo d avoids all such Q. If all members of E are bad at a current rank-two row P in that residue class, then P+jd belongs to A₂ for j=1,2. Also P+jd+s belongs to A₂ for every s in E. Take j of the three blocks avoiding the block that contains s, and adjoin s. At least one of P+d,P+2d has rank two by the choice of residue. Its own bad set still contains E. Iteration yields infinitely many rank-two totals with gaps at most 2d, contradicting upper Banach density zero.

For the counting consequence let m denote the number of remaining elements in an interval [Y+1,Y+X]. Partition their subsets by cardinality k and sum of their shifted elements s−Y. There are at most (m+1)(mX+1) classes. Within each class the ordinary subset sum is fixed. Three distinct subsets forming a sunflower would yield three disjoint petals of equal sum by deleting their common intersection. All petals are nonempty because the coins are positive. Thus every class is 3-sunflower-free. Naslund and Sawin bound the size of each such family on m elements by exp((log C+o(1))m) with C=3/2^(2/3)<2. For a fixed C′ between C and 2, (2/C′)^m ≤ (m+1)(mX+1) once m is large. Since m≤X, this implies m=O(log(2X)). Taking Y=0 gives the initial-segment bound. The result allows an infinite bad set.

The external estimate is from Eric Naslund and Will Sawin, *Upper bounds for sunflower-free sets*, Forum of Mathematics, Sigma 5 (2017), e15, [DOI](https://doi.org/10.1017/fms.2017.12).

## Dissociation for every infinite bad set

If T₂(u) is infinite, all of its finite subset sums are distinct. Cancel a common intersection in any supposed equality to leave two nonempty disjoint blocks of the same positive sum d. Choose a further bad coin z with u+z>0. For each other y in T₂(u) outside these finitely many elements, P=u+z+y belongs to A₂ and each block member s satisfies P+s in A₂ by signed subset augmentation. All but two such P have rank two, since a denomination P would form a fixed positive difference u+z with y. Starting at rank two, advance by precisely d whenever the new row still has rank two. It retains both blocks because the other block avoids any specified member s. The new row always belongs to A₂. Upper Banach density zero implies a finite upper bound K(d) on the length of every d-step progression in A₂. The iteration therefore reaches a positive denomination y+u+z+jd with 1≤j≤K(d)+1. For each fixed j the difference u+z+jd is positive and supports at most two choices of the denomination y. This contradicts infinitude.

In the eventual-rank-three branch, the additional thinness estimate N(X)=O(X^(1/3)) gives |A₂∩[0,X]|=O(X^(2/3)). The 2^k distinct sums of k bad coins up to X lie after translation in A₂ up to kX+|u|, with a possible exception for the empty subset. Hence at every fixed signed offset u, finite or infinite, one has

    limsup |T₂(u)∩[1,X]| / log X ≤ 2/(3 log 2).

The implicit thresholds in this last asymptotic need not be uniform over offsets whose bad sets are finite.

## A second family of low totals from a large cube

At a positive n of rank three, any four-coin payment involving a denomination s outside the support of its unique optimum is determined by s. Its other three entries must form the unique optimum of n−s, since a shorter payment would put s in the optimum at n. There are at most 15 four-member multisets supported on the three elements of the optimum. Consequently the number of four-coin payments is at most N(n)+15. There is also just one payment of length at most three at n.

For fixed u, take a finite set E of m members of infinite T₂(u), above |u| and at most X. Each nonempty proper F contained in E gives two distinct-subset totals u+sum(F), u+sum(E minus F), both of rank at most two. Appending their optima gives a payment of length at most four for Z=2u+sum(E). The first totals are distinct by dissociation. Any such payment admits at most 16 choices for its first submultiset, so Z has at least (2^m−2)/16 payments of length at most four. If Z lies beyond the eventual rank-three threshold and (2^m−2)/16>N(Z)+16, it must therefore belong to A₂. This comparison gives further low totals. It supplies no unbounded arithmetic progression of fixed step without an additional argument.
