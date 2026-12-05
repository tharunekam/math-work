# Two rare distances in centrally symmetric sets near convex position

Let A be a finite set in the Euclidean plane invariant under reflection through a point o. Suppose a subset C of A is in convex position and omits at most two sites of A. For every |A| ≥ 5, at least two positive distances occur on at most |A| unordered pairs of distinct sites.

At cardinalities five through eight the result holds for all planar sets by `Erdos132.SmallCardinalities.five_through_eight`. The parity of n = |A| determines the argument at larger cardinalities.

* For n = 2m, the near-convex spectrum bound gives at least m distinct distances. Under a one-rare-distance assumption the extremal frequency count forces every realized length to occur on an odd number of unordered pairs. Reflection matches the non-antipodal edges in pairs, so all realized lengths are antipodal lengths. The verified classification of this situation gives at most four sites, contradicting n ≥ 10.
* For n = 2m + 1, the center belongs to A because all other sites are paired by reflection. When n ≥ 9, `AntipodalHull.erase_center_convex` implies that the 2m noncentral sites already form a convex-position set B. Altman's theorem gives at least m lengths in B. If A has at most one rare length, its entire spectrum has at most m values by the pair-frequency bound. Thus B realizes exactly m lengths and o adds none. The canonical rigidity theorem for this equality case gives two rare distances in B ∪ {o} = A.

In the sharp four-site example, the points in cyclic order are (0,0), (2,0), (3,√3) and (1,√3). Their common diagonal midpoint is (3/2,√3/2). They are all exposed vertices. The six pair distances consist of five copies of 2 and one copy of 2√3. Thus the rare-distance set has cardinality one.

The exact statements are `CentralSaturation.near_convex_two_rare_of_five` and `CentralSaturation.four_site_failure` in `CentralNearConvexFive.lean`. The theorem `FourSiteSharpness.exact_profile` records the singleton rare-distance set and both multiplicities. The two geometric inputs are the original upstream Altman and rigidity proofs. Their Git blob IDs are `99247001612d66bd9b5ffd66090f1f4e8cea38e8` and `f8098743077b7d29be36e7c1849d5346c70a351a`.
