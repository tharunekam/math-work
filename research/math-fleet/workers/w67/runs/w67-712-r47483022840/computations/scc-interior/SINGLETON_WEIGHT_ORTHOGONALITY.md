# Weight separation and orthogonal classes of singleton owners

Work in the positive stationary support-minimal model with coefficient eight and an inclusion-minimal square cover. Let P be the generic B marks t that have an A singleton owner x_t. Write p_t for the mark's weight, r_t for its residual and Z_B for the sum of p_t r_t on B. These statements apply to arbitrary finite mark counts.

Let L comprise t∈P with r_t<3p_t/4. If p=p_t≥q=p_u for two members of L and 16q>9p, the disjoint marked-input Gram bounds of SINGLETON_STAR_PRICES.md rule out both A-pair faces of the square. The B-pair face using x_t would need 4q≤3r_t<9p/4, and the face using x_u would need 4p≤3r_u<9q/4. Both are impossible. Thus consecutive descending weights in L satisfy q≤9p/16. Each band [a,16a/9) contains at most one. If p_* bounds the p_t in P, summing the geometric sequences gives Σ_L p_t≤16p_*/7 and Σ_L p_t²≤256p_*²/175. Elsewhere p_t²≤4p_t r_t/3, and hence Σ_P p_t²≤256p_*²/175+4Z_B/3.

Let U⊆P have pairwise weight ratios strictly below 16/9. Partition the singleton owners in U by their complete orientations to all unmarked B vertices. Distinct owners in one class have disjoint marked input sets. Every selected triple lies on an alternating square, by minimality of the cover, so its two same-side endpoints are distinguished by its middle. Only the two singleton marks distinguish these owners among marked vertices, and neither may be a selected middle by their weight ratio. No unmarked vertex distinguishes these owners. Their entire through-pair missing mass M_xy is therefore zero.

By SIGNATURE_SLACK_METRIC.md the same-side Hessian H=6G+8M is positive semidefinite, where G is the weighted marked-input Gram matrix and M has zero diagonal. Scaling each owner by 1/√(6p_t) gives unit Gram vectors that are orthogonal within each class. For any t∈P and U excluding t, Bessel's inequality in each of the c occupied classes gives

    Σ_{u∈U} 16 M_{x_t,x_u}²/(9p_t p_u) ≤ c.

With m unmarked B atoms, c≤2^m. In the three-by-six family this bound is two, or one when every relevant singleton sends to the unmarked atom. The latter orientation is forced for an unmarked singleton x_u whenever B−p_u−p_0<1, since its outgoing degree is at least one. Also, when every unmarked B weight exceeds (3/4) max_{u∈U}p_u, its weight alone exceeds the Gram allowance for each pair in U and the entire group is orthogonal.

For a row a whose marked predecessor set is the disjoint union of the marked predecessor sets of other rows x_i, put h=e_a−Σ_i e_{x_i} and d_z=G_zz. Then Gh=0. The signed-circuit bound in SIGNATURE_SLACK_METRIC.md gives Δ=Σ_{i<j}M_{x_i,x_j}−Σ_iM_{a,x_i}≥0. The quantitative cross-coordinate consequence is

    2 (M_{a,z}−Σ_i M_{x_i,z})² ≤ 3 d_z Δ.

Indeed hᵀHh=16Δ, H_zz=6d_z, and (Hh)_z equals eight times the link-profile difference. Apply the two-dimensional quadratic-form inequality. In a general positive semidefinite limit, vanishing sibling links force Δ=0 and equality of the full profiles. On the fixed positive generic support, SIGNED_SIGNATURE_CURVATURE.md already rules out a partition with no selected sibling link. Combined with the present orthogonality test, a known signature cannot be represented by a comparable class of singleton owners that agree on every unmarked atom.
