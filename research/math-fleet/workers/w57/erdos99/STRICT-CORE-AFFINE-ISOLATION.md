# Strict affine isolation of the ORIGINAL diameter-spanning component

2026-12-13. w57 support, observed generation 5. Written proof extending STRICT-AFFINE-ISOLATION.md (5be58c52ec8e5b57f3a1580c834682879ce6498f). No new kernel acceptance, no independent review.

## Original-core theorem

Let A be ANY global optimizer with n>=1242 sites and attained minimum distance 1. Let C be its unique original unit-contact component containing both ends of an original diameter, D. Define U_C from its unit vectors, T_C from its internal diameter vectors by the projective moments M(z)=z^2/|z|^2. Then

    0 in int(conv T_C - conv U_C).

In particular, for every nonzero real linear functional l on the moment plane,
    max_{T_C} l > min_{U_C} l.

This restricts only original vectors of C, not all unit contacts or all diameters of A; arbitrary off-core sites cannot repair a weak moment separation of the original C. It even holds when A has unit triangles elsewhere.

Proof: use the small component translations and off-core expansion in DIAMETER-PATH.md (the original vector-preserving witness). Existence and uniqueness of C and the simultaneous elimination of cross-component diameters are the inherited results. First translate components so that all cross-component diameters strictly decrease, all intracomponent vectors stay unchanged, and no new active pair appears. Then expand the complement about a fixed center by a sufficiently small positive amount, keeping C fixed. All inequalities involving the complement are now strict (distances >1 and <D). This is exactly the two-stage construction in DIAMETER-PATH.md; it does not require triangle-freeness. C itself has only undergone a translation, so U_C and T_C are unchanged as sets of vectors.

Suppose weak separation max_{T_C} l <= min_{U_C} l for some nonzero l. Write a=min_{U_C} l, b=max_{T_C} l and use the positive definite matrix G_t=I+tH for the symmetric traceless H corresponding to l as in STRICT-AFFINE-ISOLATION.md. Apply ONLY to C the map G_t^(1/2)/sqrt(1+ta), leaving the complement fixed. For sufficiently small t>0, all inequalities involving the complement stay strict and all previously inactive within-C inequalities stay strict by finiteness. The attained minimum remains exactly 1. If b<a then the whole n-point packing has strictly smaller diameter. If b=a then the whole packing is an exact optimizer with at most two unoriented unit directions, because all its unit pairs now come from the level line l=a in U_C and no off-core pair is active. That class is excluded for n>=1242 by the original chord count and lattice determinant proof in STRICT-AFFINE-ISOLATION.md. Contradiction in both cases.

Equivalently the strict global affine distortion inequality of that file holds on the isolated component's own normalized diameter with eta_C=min_{|e|=1}(max_{T_C}e dot v-min_{U_C}e dot u)>0. In particular C has at least three unit directions (also follows directly by the same isolation procedure). When A is triangle-free, its internal diameter chord count is >=D, so for D>2 both convex polygons have ordinary interior and their interiors intersect.

## Why this helps the original problem

The old global affine test can be satisfied by irrelevant unit contacts or cross-component diameter directions. The strengthened criterion eliminates even equality cases on the critical component, using exact global optimality rather than a near packing bound. It can be checked by a finite convex-polygon test on original directions. Unlike the non-strict old criterion, a common supporting line of the two polygons does not suffice.

This does NOT show that all original near nonunit edges belong to C, nor that C is a lattice or has few directions. The proof uses an auxiliary exact optimizer only to contradict the already excluded two-direction class. It never transfers an equilateral triangle from that auxiliary optimizer to A. In particular the original universal exact-triangle root remains open. The next challenge is to derive a weak separator of these original core moments from a high-denominator matching or from a genuinely nonlocal geometric constraint.
