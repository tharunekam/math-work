# Five pentagon classes of size at least one sixth

Let a finite triangle-free graph on n vertices contain five disjoint classes of size at least n/6, with every possible edge present between consecutive classes of the pentagon. Some floor(n/2) vertices span at most n²/50 edges. More generally the same conclusion holds as soon as every class has size at least **19n/115**. There is no edge-density or degree requirement outside these five classes.

For a probability-weighted host the sufficient class mass is 19/115. In the notation of the [balanced-core construction](Balanced-pentagon-core.md), every (1−t)c+tq has a sparse half throughout **0≤t≤4/23**, for arbitrary probability measures inside the balanced classes and arbitrary outside weights. If t<4/23, equality holds precisely for a complete balanced pentagon blow-up on the positive support. In particular the equality statement applies at minimum class mass 1/6 by taking t=1/6. No equality classification at the outermost radius is needed for the 19/115 bound.

### Actual densities between the five labels

Use the ten policies, completed labels and missing-neighbor fractions of [the preceding theorem](Large-pentagon-core.md). Work with ordered energy. If a nonedge pair has mass at least one half, the larger-first construction saves at least 3/200 in mixed cost relative to 1/25. The endpoint excess at most 17/200 is strictly below (19/2)(3/200). Otherwise all ten policies fill their first two classes i,j and take enough mass in k. Define M=max(2w_i+w_j−3/5) over the directed pentagon nonedges. If M≥17/190 the maximum pair saves at least M/10 while weighted Mantel bounds the endpoint excess by 17/200 ≤ (19/2)(M/10).

For M≤17/190, all five label masses are positive. Let θ_lh be the mean missing fraction from label l into neighboring core measure μ_h. Let g_lm be the probability that independent samples from the normalized q-distributions on labels l and m are adjacent in the actual graph. For consecutive label pairs use η_lm=1−g_lm. A loopless triangle-free weighted graph imposes the following linear constraints, which hold even when two of the sampled labels coincide.

* The ten θ values, five within-label densities, five nonedge densities and five consecutive-label missing densities are nonnegative and at most one. Each within-label density is at most one half by weighted Mantel.
* For a pentagon neighbor h of l, g_ll≤2θ_lh and g_ll≤2η_lh. For nonadjacent l,m with common neighbor h, g_lm≤θ_lh+θ_mh. The core-neighborhood inequalities follow from disjoint neighborhoods at the ends of an actual edge.
* For every triple of labels r,s,t, including repetitions, g_rs+g_st+g_tr≤2. Take three independent samples with those labels. At most two of the three pairs are edges in any outcome. In particular g_lm≤η_lh+η_mh whenever h is the common neighbor of l,m.
* On every nonempty subset P of labels, Σ_(l,m in P) g_lm ≤ |P|²/2. Apply weighted Mantel after assigning the same aggregate mass to each label in P.

These constraints depend on the actual host and the normalized within-label distributions. They are unchanged when the five aggregate masses are varied in a barycentric calculation. The [checker](verify-one-sixth-pentagon-core.mjs) constructs the full nonnegative-variable system Ax≤b with 25 variables and 121 valid rows, retaining redundant inequalities.

### A finite linear certificate for a continuum of class weights

Use the uniform average E over the ten halves and the selected masses y_l. Its mean mixed cost is exactly 1/25−Σ θ_lh D_lh with D_lh=E[y_l u_h]. Write T_l=E[y_l²] and B_lm=2E[y_l y_m]. The mean ordered q-half excess over 1/25 is

    −S + Σ_l T_l g_ll + Σ_{nonedge {l,m}} B_lm g_lm − Σ_{edge {l,m}} B_lm η_lm,

where S is the nonnegative sum of five squares from the preceding theorem. This is an exact identity because the selection in each label is proportional to its actual q-distribution. We prove that this excess is at most (19/2)Σ θ_lh D_lh.

Write w=1/5+(17/190)z. Eliminate the zero sum of z. Intersect the ten halfspaces 2z_i+z_j≤1 with the sign choices of z_a+z_b on the five unordered nonedges. The boundedness argument and signed-determinant vertex enumeration are the same as in the [preceding proof](Large-pentagon-core.md). The checker reconstructs 136 normalized possible vertices, all of which have positive weights and valid half selectors. It enumerates every pair with compatible signs, including its diagonal. There are 2,661 physical pairs. Rotation and reflection reduce these to 292 representatives; the program checks each symmetry against the original cycle and all ten price-ordered policies.

At each pair polarize the quadratic terms, take the symmetric mean of the two linear endpoint terms, and clear their positive denominators. The desired inequality becomes c·x≤R with integer coefficients. The [explicit duals](one-sixth-density-duals.json) give nonnegative integer weights y and a positive integer denominator d satisfying

    Aᵀy ≥ d c,       bᵀy ≤ d R.

These inequalities imply c·x≤R on every actual density vector. The standalone checker verifies 7,167 positive integer multipliers using the original physical label tables, without an optimizer. With the same x at every vertex, nonnegative barycentric interpolation proves the claim throughout each closed sign region. It reconstructs all 292 representatives and 2,661 polarized pairs; 256 representative dual objective bounds are strict.

For a chosen pair in the large-imbalance case, or the ten-policy average in the low-imbalance case, the resulting ordered cost is at most 1/25−2t(1−t)D+t²(19/2)D, where D is the applicable mixed saving. Since 2(1−t)≥(19/2)t exactly when t≤4/23, some physical interpolated half meets the bound. To obtain the class-mass formulation choose t=4/23 and take c proportional to the original positive weights inside each selected class. Each class supplies the required (1−t)/5=19/115. The endpoint rounding in the original graph gives the floor-half statement for uniform vertex weights.

If 0<t<4/23 and D>0, interpolation is strict. A positive M in the large-imbalance branch gives a strict saving. In the remaining branch, D=0 forces every nominal core neighbor to be seen throughout the positive class, by the ten-policy pricing identity. Triangle-freeness then excludes every extra edge, unequal label masses give a strictly positive square sum, and any missing positive consecutive edge strictly lowers one of the ten costs when the labels are balanced. This yields the stated equality classification. A complete balanced pentagon blow-up has minimum unordered half energy 1/50 as checked in the initial proof.
