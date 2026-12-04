# An explicit half-distance threshold for every rational-angle configuration

Let P be a finite set of n≥924 real plane sites, no three collinear, whose triangle angles are rational multiples of π. Then P determines at least floor(n/2) distinct positive distances. Coordinates, distances, and their inverses need not be algebraic integers. More precisely, either at least n−1 sites lie on one circle, or all sites lie on a circle with possibly its center added.

Normalize two labels to 0 and 1 by a complex similarity. The doubled bearing δ(z)=z/conj(z) of every edge is a root of unity. For edges at an endpoint of the normalized baseline this follows directly from the angle with the baseline. For an edge elsewhere compare its bearing to a joining edge from one baseline endpoint; the quotient of their doubled bearings is the exponential of twice a rational multiple of π and hence a root of unity. All bearings lie in a finite cyclic group μ_M, which may be enlarged to the full group of roots in its generated cyclotomic field. For a third site z, writing ξ=δ(z) and η=δ(z−1) gives

    z = ξ(1−η)/(ξ−η).

The denominator is nonzero by no three collinear. Thus all sites already belong to C=Q(ζ_M).

When 4 divides M, the automorphism τ(ζ_M)=−ζ_M induces parallel or perpendicular corresponding edges in the conjugate configuration. The [parallel-or-perpendicular redrawing theorem](parallel_perpendicular_descent.md) for n≥18 gives a circle containing at least n−1 original sites, or τ(z_i)=c z_i+b for all sites. The first branch proves the half bound. In the second, the two fixed endpoints imply b=0 and c=1, placing every site in the fixed field Q(ζ_(M/2)). The doubled directions also belong to the smaller field since it is stable under complex conjugation. Repeating gives the circle branch or sites and their root bearings in a cyclotomic field of odd conductor t.

On the odd conductor field the automorphism σ(ζ_t)=ζ_t² has σ(δ(u))=±δ(u)² on every edge. It commutes with conjugation and preserves nonzero triangle areas, giving a second general-position configuration. The [doubled-angle theorem](odd_angle_doubling.md) places the original configuration on a circle with possibly its center at this cardinality, and hence proves the half bound here as well. Compared with the qualitative rational-angle classification, this argument supplies the elementary explicit value 924 for the half-distance conclusion. The first dyadic branch by itself puts n−1 sites on a circle; the proof does not prescribe the last position in that branch.
