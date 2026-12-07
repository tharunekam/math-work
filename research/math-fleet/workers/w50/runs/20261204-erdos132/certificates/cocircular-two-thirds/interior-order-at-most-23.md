# The interior observer only requires orders up to 23

Retain the notation of the two-thirds-circle proof. Suppose 0<β<1 and let A=(1−β²)/2. The old-spoke angles are θ=acos(A+β cos φ). On each half-period of φ, θ is strictly monotonic. Its global secant bound |Δθ|<|Δφ| holds by the differential formula in CircleCalculus and the mean-value theorem. After both coordinates are scaled by t/(2π), a horizontal difference of consecutive hits is a positive integer, and its absolute vertical difference is a positive smaller integer. Thus a horizontal gap is at least two; a gap of two forces signed slope ±1/2.

For each such gap, the mean-value theorem supplies an interior point with the same angular derivative. Distinct consecutive gaps have disjoint interiors. At each point with the absolute derivative 1/2, writing c=cos φ gives

    -3β²c² + 2Aβc + (4β² + A² − 1) = 0.

The leading coefficient is nonzero. Cosine is injective on each half-period, so at most two such gaps occur per half. When either half has no hits it contributes no gaps; assign common endpoints to only one of the halves. There are at least E−2 gaps for E total hits. Their summed horizontal length is at most t and at least 3(E−2)−4, hence 3E≤t+10. Because floor(t/2)≤E, the polygon order t is at most 23. This replaces the earlier four-arc interior argument and entirely avoids dividing the interval at an inflection. The exterior analytic bound is still 51.
