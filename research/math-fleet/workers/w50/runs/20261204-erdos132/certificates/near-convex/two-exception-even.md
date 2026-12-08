# The even case with two exceptions to strict convex position

Let A have even cardinality n≥6 and contain a subset C of at least n−2 points in strictly convex position. If its Euclidean diameter has at least two realizing pairs, or if some such C omits the diameter length, then A has two rare distances. More generally the same theorem holds for ANY known rare length which occurs at least twice in A or is absent from C.

For n≤10 use the verified finite range. Write n=2m≥12. Under a one-rare hypothesis the spectrum of A has at most m labels by the unordered pair budget. If C has at most floor(|C|/2) labels, the Altman/Fishburn extremal theorem gives a circle containing at least |C|−1 of its points (the direct classification actually gives all points at exact equality). At least n−3>2n/3 points are therefore cocircular, contradicting the two-thirds-circle theorem.

Otherwise |spectrum C|≥m, so both C and A attain exactly m labels. There are m−1 abundant labels, each with at least 2m+1 pairs. Their minimum total leaves precisely one of the m(2m−1) unordered pairs for the rare label. Every one of the m labels is present in C. This contradicts either alternative in the statement. In particular any unsolved even two-exception case would have a single diameter pair, both of whose endpoints lie in every such C; every other length occurs exactly n+1 times.

As an application, the condition holds for every even n where disjoint physical diameters cover at least n−2 sites and there are at least two such diameters. Their endpoints are exposed vertices, giving the required convex subset. The odd case in which the matching covers n−1 sites already follows from the prior one-exception result. These statements allow additional diameter chords between matched sites.

NearConvexTwoExceptional.lean uses the same canonical rareDistances and existing convex_core/TwoThirdsCircle consumers as NearConvexRigidity.lean. Its official grade can run once the pinned circle and published-convex provider artifacts are available. The external classification is Peter Fishburn, “Convex polygons with few intervertex distances”, DOI 10.1016/0925-7721(94)00020-V.
