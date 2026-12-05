# Uniform first-order control at the 102 sharp vertices

Fix a sharp capacity c. Randomize uniformly among its ten balanced pentagon-class splits (h, c−h). For any target capacity v, choose a half s minimizing the mixed paired energy

    B(h,s) + B(c−h,v−s).

This is a linear minimization over a box with one mass equation. Fill vertices in increasing order of their coefficients in B(2h−c,s) until half the target mass has been used. This gives the exact minimum even when coefficients tie.

The average of these ten minimum mixed costs is at most 2/25 at every one of the 19,688 vertices v. So it is at most 2/25 throughout their convex hull. Indeed, interpolate the individual minimizing target halves with the same barycentric coefficients to obtain feasible choices for the new weighting. The mixed cost is linear for each of the ten fixed reference halves. This assertion uses one fixed reference distribution for all directions simultaneously.

At each sharp c, only 4 to 34 target vertices have average equal to 2/25. Every strict pair has mixed energy at most 2/25 − 3/4000. The list uses sorted capacity-table indices. The native verifier recomputes every greedy minimum and every listed equality and checks the exact smallest positive gap.

For a convex combination v of target vertices let β be the total coefficient of its strict directions for c. Taking the interpolated choices gives mixed cost at most U−3β/4000 with U=2/25. The terminal combined energy is at most 1/2 since each half has mass 1/2. Along (1−t)c+tv the mean combined energy is therefore at most U−2t(1−t)(3β/4000)+(1/2−U)t². It is at most U for t≤β/(280+β). In particular one fixed construction works over the whole convex hull of all strict directions for t≤1/281. At any such point, one of the ten policies attains the mean or less and can be rounded to the registered extreme half. The flat directions require separate second-order control to extend this quantitative neighborhood.

## A neighborhood in every admissible direction

For each sharp c, the **union of the supports of all its flat target vertices** admits one homomorphism to the five-cycle. The explicit map in star-flat-colorings.json uses the original graph labels and sends edges to consecutive classes modulo five. Every flat target puts exactly one fifth of its mass in each class. The 102 maps pass all 1,380 flat-target checks, including the source c itself.

Choose the ten balanced half policies on these five classes and lift the same policy on every flat target. The paired mixed energy of any two flat targets is at most U=2/25: the five-cycle contains every possible image edge and both class-mass vectors are the uniform one. At c its support is a complete blow-up, so these ten choices are precisely the ten source policies used by the greedy directional computation.

For each strict target keep the greedy target choice for each source policy. Any two target policies, flat or strict, have paired mixed energy at most M=2/5. Indeed each vertex neighborhood is independent in the triangle-free Vega graph and has capacity at most 2/5. The two selected parts are nonnegative and their paired mixed energy is at most the mixed energy of the two whole capacities.

Represent an arbitrary v in the closed outer polytope as a convex combination of its vertices, and let β be the total mass of its strict directions. At c the mean cross cost of these target choices is at most U−3β/4000. Within v, the flat-flat contributions cost at most U, and the other ordered pairs have total coefficient 2β−β² and cost at most M. Hence the mean cost at v is at most U+2(M−U)β. Interpolating from c with parameter t gives the upper bound

    U + β t (1283 t − 3) / 2000.

Consequently **for every v in the entire 15-dimensional outer polytope and every 0≤t≤3/1283**, (1−t)c+tv has an extreme paired half of energy at most 2/25. This conclusion holds at each of the 102 sharp capacities, including all the formerly flat directions. Each resulting region is a full-dimensional homothetic copy of the original polytope. The certificate does not require either the strict density or the four strict crown-positivity hypotheses.
