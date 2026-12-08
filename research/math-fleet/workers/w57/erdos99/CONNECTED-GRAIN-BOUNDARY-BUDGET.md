# Connected grain boundary budget with arbitrary phases

2026-12-08 UTC. w57 generation 2. Written mathematics only, not Lean-verified or independently reviewed. Extends DIAMETER-GRAIN-EXCEPTION-BUDGET.md (18686fa59a8913f632b015dfd75abd8a7746ff46) by using the noncrossing partition from DIRECTION-DEFECT-COMPONENTS.md. The original native diameter count is used only in the final corollary.

## Statement

Let A be a finite planar one-separated set of diameter D>=1. Let B consist of b exceptional diameter endpoints. Partition the remaining diameter endpoints into K nonempty classes, K>=1. Assume each class lies in a connected embedded polygonal graph in conv(A), and these graphs are pairwise disjoint. (For example take disjoint connected components of an original unit contact subgraph.) Only the assigned terminal sites of a class need lie within epsilon<=1/16 of a translated rank-two lattice of minimum distance at least one. The lattice phases may be completely different. Let R<=K count the distinct untranslated lattices used, counting rotated lattices as distinct if they differ as subsets of the plane.

For all 1<=L<=D, writing T=min(R^2,4K), the total number m of oriented diameter pairs satisfies

    m <= 4b + 8K + 6*pi*D/L
            + 625 T L^4 (L+1+32 epsilon D)
            + 100 R L^2 (L+1) + 1600 R epsilon D L.       (1)

The constants are deliberately loose. In particular for a sequence of original triangle-free global optimizers with D->infinity, K=o(D), bounded R and epsilon=o(1), one has liminf b/D >= 1/2. Neither a bounded number of phases nor a maximum diameter degree bound is required. For unbounded R, the same conclusion holds under K=o(D) if some L->infinity satisfies L<=D, T L^5=o(D) and T epsilon L^4=o(1).

## 1. Cyclic order and run budget

Every diameter endpoint p with partner q uniquely maximizes the functional x -> (p-q) dot x on A, as shown in DIAMETER-GRAIN-EXCEPTION-BUDGET.md. Thus it is a strictly exposed vertex. As a direction traverses the unit circle once counterclockwise, the uniquely exposed vertices occur in their counterclockwise boundary order, with each vertex occupying a single open normal cone (the intervening ties occur at edge normals). Consequently the starting endpoints of any subset of oriented diameter pairs, ordered by their displacement angles, occur in boundary cyclic order, with repetitions contiguous. Ending endpoints occur in boundary cyclic order too: the normal direction is the negative displacement, which rotates in the same sense. Degenerate collinear A has at most two oriented pairs and can be handled directly by (1).

The cyclic word of good-class labels of distinct good endpoints in hull order contains no alternating C,E,C,E subsequence on distinct labels, by the disjoint polygonal path/Jordan arc argument of DIRECTION-DEFECT-COMPONENTS.md. More explicitly, paths in the two disjoint connected drawings between alternating endpoints, pushed slightly inside the hull away from the endpoints if necessary, would be disjoint proper arcs in a disk joining alternating points, impossible. Compress consecutive equal labels, including across the seam. There are at most 2K-1 runs: in a linear word cut anywhere, the gaps after successive occurrences of its first label have disjoint alphabets, since a repeated label in two gaps gives an alternating subsequence. Induction on alphabet size then gives length <=2K-1 after compression. Deleting endpoints and repeating some consecutively cannot increase the number of cyclic changes. In particular any oriented diameter subfamily's good start-label or good end-label sequence has at most 2K cyclic changes (when constant, zero).

For a subfamily of m' oriented diameter vectors, their cyclic outgoing gaps have total arc length 2*pi*D, so at most 2*pi*D/L are long (>L). Vectors are one-separated and the displacement between either pair of matched endpoints has length at most the vector difference, by the midpoint square identity of ROBUST-DIAMETER-GRAIN-OBSTRUCTION.md. For a short gap, its chord has length in [1,L] and the starting positive tangent is within L/(2D) radians of its chord direction. An arc of length a contains at most a+1 selected vectors. Singleton subfamilies have a long outgoing gap; empty ones need no counting.

## 2. Good-good pairs

Order the oriented pairs with both endpoints good by displacement angle. At most 4K gaps change either class label. Discard these gaps. The ordered class-pair label is constant on each of at most 4K cyclic blocks, counting a constant nonempty family as one block. Thus at most 4K ordered lattice-pair types occur, and also at most R^2. The remaining short gaps have endpoints p,q and r,s in unchanged respective classes, so the same translated lattice is used on each side of the gap. Approximating r-p and s-q gives vectors a,c in the corresponding untranslated lattices with lengths <=L+1. Their difference z=a-c differs from the true diameter-vector chord by <=4 epsilon, so |z|>=3/4. There are at most 625 L^4 choices of (a,c) per ordered lattice pair, since a one-separated lattice has at most 25 L^2 points in a disk of radius L+1, including zero. The angle from z to the chord is <=16 epsilon (positive scalar product and arcsine bound).

For each possible z, the starting tangent is in an angular arc of half-width L/(2D)+16 epsilon, hence at most L+1+32 epsilon D such starts occur. This counts all starts across all phases, not separately for each phase. Including changed labels and long gaps,

    m_good <= 4K + 2*pi*D/L + 625 T L^4(L+1+32 epsilon D). (2)

This improves the earlier K^2 independent class count and uses only one total long-gap budget.

## 3. Mixed pairs

Consider only oriented pairs starting at B and ending good, of number M. The cyclic starting-site word has at most b changes by normal-cone contiguity. The ending-class word has at most 2K changes by Section 1. Discard at most b+2K gaps where either changes, and discard at most 2*pi*D/L long gaps. For every remaining short gap the exceptional start is literally unchanged, and the two good endpoints belong to the same class. Thus its chord differs by at most 2 epsilon from a nonzero lattice displacement z of length <=L+1. Its direction differs from z by at most 4 epsilon/|z|. This count is independent of the exceptional center and the phase. For each of the R untranslated lattices there are <=25 L^2 such z, with sum 1/|z|<=100 L by the half-unit disk and dyadic counts in ROBUST-DIAMETER-GRAIN-OBSTRUCTION.md.

Consequently the same directional arc count yields

    M <= b+2K + 2*pi*D/L
              + 25 R L^2(L+1) + 800 R epsilon D L.         (3)

In contrast to the general arbitrary-grain exception estimate, the leading b term here has no K multiplier. The other orientation counts exactly M by reversal. The oriented pairs with both endpoints in B number <=2b by the cyclic endpoint-change argument of DIAMETER-GRAIN-EXCEPTION-BUDGET.md. Adding (2), twice (3), and 2b proves (1), with the harmless increase of 50 to 100 in the R L^2 term.

## 4. Consequences and exact scope

For bounded R and epsilon=o(1), choose L=min(D^(1/6),epsilon^(-1/5)) with the second term omitted when epsilon=0. Then all error terms in (1) divided by D tend to zero if K=o(D). More generally, under K=o(D), the stated three conditions on L and T imply that the remaining error terms are o(D), since R<=T, L>=1. (The latter inequality follows from R<=K and R>=1.) For the native-checked original diameter count of DIAMETER-COUNT.md, a triangle-free global optimizer with n>=3 has m>=2D. Thus 2D<=4b+o(D), giving liminf b/D>=1/2. If B is empty and epsilon=0, for example, any connected-class cover with K=o(D) and bounded R is impossible, even with an unbounded number of phases. This is a conditional exact-triangle criterion for the ORIGINAL optimizer, not for rounded sites or a different minimizer.

The planar connection assumption is essential to this improvement; arbitrary endpoint grains need not satisfy the nonalternation property. Interior patch rounding has not yet established the hypothesis on boundary endpoints, nor K=o(D). The unrestricted nonunit matching is not excluded and the root remains open. No native proof or upstream publication is asserted.
