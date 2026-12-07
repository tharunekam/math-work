# Linear transfer across arbitrary western distances

Write F_i(a,n) for the number of flips at site i during the n updates starting at time a. For every odd k≥1 and every Rule 30 orbit,

    F_(z−k)(a,n) ≤ (k+1) F_z(a,n+k) + 1.

A downward flip at z−k is exactly an adjacent pair of black cells with right endpoint z−k. The western-pair theorem therefore supplies a center flip at an update s between the marked update t and t+k inclusive. Choose any such s for each mark. Downward flips at one site are never consecutive, so the map t ↦ (floor((s−t)/2),s) is injective. At most (k+1)/2 marked updates can charge a given center flip. Doubling the number of downward flips differs from total variation by at most one.

For even k≥2, first apply the adjacent-site inequality and then the odd-distance estimate at k−1. This gives F_(z−k)(a,n) ≤ 2k F_z(a,n+k−1)+4. Thus the asymptotic loss in spatial distance is linear for arbitrary offsets. For the fixed distances three and six, the accompanying sharp potentials improve the numerical constants further.

Positive lower density of flips at any one fixed western site implies positive lower density of both colors at the center. Whether that premise holds for the distinguished singleton remains open. The Lean candidates for the arbitrary odd-distance statement are WindowCharging.lean and WesternCounting.lean. A verified status requires the separate native gate.
