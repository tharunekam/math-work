# The number of pinned certificates

For a finite planar site set A, write R for its number of rare distances. Call (o,d) a pinned certificate if o belongs to A and three neighbors at distance d from o have pairwise nonparallel displacement vectors. Let B be the number of distinct such ordered site/radius pairs, E their set of sites, C their set of radii, and T the set of positive realized distances whose doubles are absent. Then

    |A| ≤ 4(R+1) + 5B.

To prove it, keep only the subset S=A∖E. For any two distinct sites of S that are its diameter endpoints, one of their distances to each site lies between half the diameter and the diameter. This interval contains at most |T|+1 lengths from the full configuration. Each such circle about either endpoint contains at most two sites of S. Indeed, a diameter endpoint is never the midpoint of two distinct sites of S. Three different sites on one of these circles would therefore give three nonparallel directions, certifying its center in the full A, contrary to its membership in S. This gives |S|≤4(|T|+1), also valid if |S|≤1.

Every frequent terminal distance has a pinned certificate, so |T|≤R+|C|. As |E|≤B and |C|≤B, the claimed inequality follows. In particular, a sequence of hypothetically bounded rare-distance count contains linearly many actual pinned scalar-Gram constraints, counted by the pair of their site and radius. No height, arithmetic, or regularity assumptions enter the argument. The Lean proof is in incidence/TerminalStarIncidences.lean and awaits its native dependency check.
