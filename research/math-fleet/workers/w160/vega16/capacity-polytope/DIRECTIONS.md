# Uniform first-order control at the 102 sharp vertices

Fix a sharp capacity c. Randomize uniformly among its ten balanced pentagon-class splits (h, c−h). For any target capacity v, choose a half s minimizing the mixed paired energy

    B(h,s) + B(c−h,v−s).

This is a linear minimization over a box with one mass equation. Fill vertices in increasing order of their coefficients in B(2h−c,s) until half the target mass has been used. This gives the exact minimum even when coefficients tie.

The average of these ten minimum mixed costs is at most 2/25 at every one of the 19,688 vertices v. So it is at most 2/25 throughout their convex hull. Indeed, interpolate the individual minimizing target halves with the same barycentric coefficients to obtain feasible choices for the new weighting. The mixed cost is linear for each of the ten fixed reference halves. This assertion uses one fixed reference distribution for all directions simultaneously.

At each sharp c, only 4 to 34 target vertices have average equal to 2/25. Every strict pair has mixed energy at most 2/25 − 3/4000. The list uses sorted capacity-table indices. The native verifier recomputes every greedy minimum and every listed equality and checks the exact smallest positive gap.

For a convex combination v of target vertices let β be the total coefficient of its strict directions for c. Taking the interpolated choices gives mixed cost at most U−3β/4000 with U=2/25. The terminal combined energy is at most 1/2 since each half has mass 1/2. Along (1−t)c+tv the mean combined energy is therefore at most U−2t(1−t)(3β/4000)+(1/2−U)t². It is at most U for t≤β/(280+β). In particular one fixed construction works over the whole convex hull of all strict directions for t≤1/281. At any such point, one of the ten policies attains the mean or less and can be rounded to the registered extreme half. The flat directions require separate second-order control to extend this quantitative neighborhood.
