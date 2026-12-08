# A five-cycle of diameters above the square-root-two ratio

Let the nonisolated diameter graph be precisely a five-cycle, and let D be the ratio of the diameter to the second distinct distance, normalized to one. If D>√2, the finite two-rare conclusion of Erdős 132 holds at every n≥5. Every four consecutive vertices of the cycle induce a diameter path, so D≤φ by the projection inequality. The equality case uses the existing pentagon theorem. Assume √2<D<φ.

Use the four-site coordinates of double-star-above-root-two.md: U,V=(∓R,0), R=D/2, P=(p,f_D(p)), Q=(−q,f_D(q)), where .353<p,q<.647, p+q≤1 and .40<f_D(p),f_D(q)≤1. The fifth site is L with diameter edges LP,LQ. The five non-diameter pairs among the marked endpoints E are ordinary sides forming a five-cycle. Every site of I=A∖E lies in all five unit disks about E and the first four disks already give diam(I)<1 by the analytic estimate in the double-star note.

## The unit sides in E form a matching

Suppose two unit sides share an endpoint. Relabel so their common endpoint is L and its two unit partners are U,V. Then L=(0,±H), H=sqrt(1−R²). The upper choice gives |L−P|<1 because p<.647 and |f_D(p)−H|<.42, contradicting the required diameter. Hence L=(0,−H). Subtract |P−U|²=|P−L|² to get

    f_D(p) = (R p+(R²−H²)/2)/H.

The left side decreases strictly in p; the right side increases strictly. Reflection in the vertical axis gives the very same equation for q, so p=q and p≤1/2 from |P−Q|≤1. At 1/2 the decreasing curve strictly exceeds the increasing line. Indeed

    4 H² f_D(1/2)²−(R+R²−H²)²
        = −(D²−D−1)(D²+D−2) > 0.

Both compared quantities before squaring are positive. The intersection therefore has p>1/2, contradiction. The number t of unit endpoint sides is at most two. If it is two, the sides are disjoint; by a cyclic relabeling of the five-cycle they are PV and QU. This forces p=q=(D−1/D)/2. The symmetric disk estimate in double-star-above-root-two.md gives diam(I)≤1/√2, so their intervening side |PQ|=D−1/D∈(1/√2,1) supplies a positive third distance absent from I.

## Boundary sites

If m₁>n, let h count the I sites on the boundary of the intersection of all five unit disks. Their total unit incidence is at most h+5 by the disjoint-arc-gap proof in the companion note. Thus h≥n−4−t. These h sites are in strict convex position. If t≤1 then h≥n−5 and their number of distinct distances is at most J−2; if t=2 then h≥n−6 and at most J−3. The pair count for five diameter edges and every other length abundant gives J≤(n−1)/2 for odd n and J≤n/2−1 for even n. In both cases the h-site number of lengths is ≤floor(h/2). The convex minimum-distance classification places h−1 or more on a circle. At n≥18 this is at least 11, forcing that circle to equal one of the five unit circles since any distinct circle meets their union in at most ten points. The sites have diameter strictly below 1 and therefore lie on a unit-circle arc shorter than π/3. At least h−2 distinct distances from an arc-end site contradict the upper bound.

At n=17, removing three vertices covering every edge of the five-cycle leaves fourteen sites exhibiting at most seven distances (eight in the whole configuration, less the missing diameter). The ordinary W50 fourteen-site-core theorem through thirty sites rules this out. The smaller orders use the published-classification small-order results. This is an ordinary theorem; no assembled Lean receipt is claimed.
