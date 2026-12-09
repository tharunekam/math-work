# Diameter endpoints covered by several lattices

Fix k ≥ 1. Suppose that the endpoints of all diameter chords of an n-point optimizer belong to the union of k translates of one-separated planar lattices. Each translate may have its own basis, orientation, and covolume. Other sites have no lattice restriction. Then all sufficiently large such optimizers contain a unit equilateral triangle. The argument below gives an explicit bound depending only on k. It also applies when each within-class difference set is one-separated on the required length scale.

Suppose to the contrary that an optimizer A contains no unit triangle. Let D be its diameter. Use the checked chord-count theorem to choose a connected subset C with full diameter carrying at least D distinct unordered diameter chords of A. The finite set P of oriented displacement vectors of those chords has at least 2D elements, all on the circle of radius D. A displacement determines its ordered endpoints. Assign each endpoint one of the k translates containing it, breaking ties arbitrarily. Color each displacement by the ordered pair of its two endpoint labels. There are at most m = k² colors.

Set L = 13m. Within each one-separated lattice, the possible differences of norm less than L number at most (2L+1)². Indeed, the open disks of radius 1/2 about the differences are disjoint and lie in the disk of radius L+1/2. Let F contain the short within-grain differences realized by the endpoints, and put H = F−F. Thus |H| ≤ k²(2L+1)⁴. The lattice directions need not agree between grains.

For two diameter vectors x=p−q and y=r−s of the same color, the matched endpoint estimates give |r−p| ≤ |y−x| and |s−q| ≤ |y−x|. If |y−x|<L, both site differences belong to F and y−x=(r−p)−(s−q) belongs to H.

A nonzero t is the displacement of at most two ordered pairs of points on a given circle centered at zero. Indeed, a possible starting point lies in the intersection of that circle and its translate by −t; subtraction of the two squared circle equations gives a line. Thus at most 2|H| elements of P can be the start of an ordered pair of distinct elements whose difference belongs to H. Delete those starting points. If D>2|H|, the remaining set has more than D points.

For D ≥ 2m, partition the principal arguments into bins indexed by the integer part of (arg+π)D/(13m). Fewer than D/m bins suffice since 2π<6.5 and ceil(D/(2m))<D/m. Consequently two of the remaining sites have the same color and bin. Their chord has length less than 13m, so their nonzero difference belongs to H. Its starting point was deleted. This contradiction proves

$$
D\leq\max\{2k^2,\;2k^2(26k^2+1)^4\}.
$$

By the packing estimate n ≤ κ(D+2)², κ=π/(2√3), this also gives a cardinality bound. In particular, along any unbounded sequence of triangle-free optimizers, the minimum number of one-separated lattice translates needed to cover the diameter endpoints tends to infinity, at least on the order of D^(1/10). The number of arbitrary off-lattice sites elsewhere in the configuration does not enter the estimate. This does not control endpoints that require an increasing number of lattice placements.

The finite-step mechanism is independent of the covolume proof for a single coset. A difference of vectors from incommensurate lattices may lie in a dense additive group; the bound above uses only increments of bounded length in each separate lattice.

The marked-circle modules encode the counting and geometry. The worker's Lean endpoint-and-packing formulation may use the slightly looser bound from the existing verified density estimate in lieu of the half-disk packing argument.
