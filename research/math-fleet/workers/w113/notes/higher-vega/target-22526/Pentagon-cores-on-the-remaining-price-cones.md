# The five-cycle cores on the three remaining price cones

On the original twelve-site Vega support 22526, the physical sites in local bit order are 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12 and 14. The following results concern nonnegative normalized real weights in the union of price cones 2, 32 and 34 for the maximum independent set with local mask 668.

**There are three contractible components of the exact equality locus on the independence boundary of mass 2/5.** Enlarging each balanced five-cycle blow-up to the set of weightings with every one of its five class masses at least r gives the same nerve throughout the entire interval 2/15 < r ≤ 1/5. In particular all these enlarged unions have three contractible components. For r = 19/115 each member of this union has an actual sparse half by the independently proved thick-core theorem at ab193554dc168e53c14ac59281f02310ee8cff73.

## The complete physical list

There are 21 inclusion-maximal induced complete five-cycle blow-ups in this twelve-vertex graph. To enumerate them, take each of the 4,096 vertex subsets and group its vertices by equality of their neighborhoods in that subset. A complete blow-up has five nonempty twin classes. Its quotient is a simple 2-regular graph on five vertices, hence a cycle. Vertices with the same open neighborhood cannot be adjacent in a loopless graph. Every pair of distinct twin classes is completely joined or completely nonadjacent. Conversely, every positive five-cycle core extends to one of the maximal sets on the list. On a selected five-cycle its labels in the extension differ only by a cycle automorphism, and the neighbors of a further vertex on this cycle determine its class. Thus the extension preserves the five old class masses up to permutation. Complete joins to consecutive classes in a triangle-free graph also force independence within each class and absence of all nonconsecutive edges. The smallest class mass cannot decrease under extension.

For each physical maximal core and price flag, maximize the smallest class mass over the original price polytope. A convex combination of original normalized generators supplies the lower bound. A probability distribution on its five classes supplies the matching upper bound because its mean class mass bounds the minimum at every original ray. The independently verified class-floor certificate gives all 42 optima and 51,135 comparisons against the full original generator lists. The largest possible floor is always either 1/5 or at most 2/15. The following table gives the only cores capable of reaching any floor strictly between these numbers. The masks here use the original twelve-site order.

| Price flag | Maximal local core masks attaining 1/5 |
| --- | --- |
| 2 | 623, 877, 951, 957, 3916, 3996 |
| 32 | 251, 475, 990, 1014, 3481, 3996 |
| 34 | 3481, 3916, 3996 |

At mass floor 1/5, normalization forces every class mass to be exactly 1/5 and all other weights to vanish. These are precisely the equality capacities on the independence boundary by the threshold theorem at e38989f6f30f9ca798008d5a77325180e8fe8b90. Every such capacity on these cones has maximum independent mass 2/5 because the maximum independent family on the occupied five-cycle consists of two nonconsecutive classes.

## Intersections and the three components

Each cell indexed by a price flag and a maximal core is a closed convex polytope. A joint floor for several cores is the minimum of all their class masses at one weighting. The same physical convex-combination and dual-distribution certificates give all 70 nonempty subfamily optimization problems in flags 2 and 34. Reflection of the original 12-site adjacency gives flag 32. At every floor 2/15 < r ≤ 1/5, the maximal same-flag subfamilies have the following incidence graphs.

* In flag 2, the graphs are the path 623–877–957–951 and the edge 3916–3996.
* In flag 32 they are the reflected path 251–475–990–1014 and the edge 3481–3996.
* In flag 34 the graph is the path 3481–3996–3916.

To glue the flags, write Rⱼ = 10w(I) − 3 − 5w(I∩N(j)). The two price coordinates that distinguish these flags are the physical sites 2 and 6, at local positions 1 and 5. They are adjacent. The maximal independent subsets of the two cheap sites in flag 34 are therefore the two singleton sites. The intersection of flag 2 with flag 34 is exactly its face R₆ = 0, and for flag 32 the analogous face is R₂ = 0. Meeting flags 2 and 32 forces both equalities and both singleton capacity conditions, so this intersection is also contained in flag 34. Every original extreme ray of flag 34 has both written price forms nonnegative. The complete ray list on a zero face follows by retaining the rays on which its price form is zero. The two single-tie faces have 723 rays each, and the double-tie face has 393.

On these three faces, 21 further rational optimizations give the full cross-flag nerve. Any maximal core eligible on a common face must already be one of the three eligible cores of flag 34. The flag-2 seam admits the joint pair 3916 and 3996, the flag-32 seam admits the joint pair 3481 and 3996, and the simultaneous seam admits only 3996. All excluded joint floors on these seams are at most 4/35. The two joint optimization files together check another 90,790 original ray comparisons.

The full nerve has 15 vertices, 19 edges, 9 triangles and 2 tetrahedra. The verifier records 21 elementary simplicial collapses, leaving precisely three isolated vertices. Each collapse removes a facet and one of its codimension-one faces that belongs to no other facet. The finite convex-set nerve theorem applies separately at every indicated floor. The balanced set and each corresponding larger neighborhood have the same component correspondence under inclusion. The result describes the three specified closed price cones. It does not assert an equality classification at unproved weightings of smaller independence mass.

Run `python verify_pentagon_class_floors.py` for the exhaustive single-core envelope and `python verify_pentagon_nerve.py` for the joint certificates, original price-boundary identifications and simplicial collapses.
