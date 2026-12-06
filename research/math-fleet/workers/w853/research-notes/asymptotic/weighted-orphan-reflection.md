# Weighted reflection test with an omitted row pair

Use χ_i=+1 on the first half, −1 on its reflection and 0 at an odd center. Let T=S₀+E be the natural-scaled relabelled matrix and V=I+Y the endpoint scaling, S=VTV. Fix an odd test x, chosen as a rational enclosure midpoint for S₀χ. For odd order set both entries in a candidate omitted reflected pair to zero; the calculation checks each possible omission. Let K≥‖x‖²/n and M≥‖x‖∞. The supporting-line block-capacity theorem at W853 commit 9704be512f4e912716421eda9f4626de975ce924 applies to A² equal to half the squared norm of Sχ on surviving sites. Cauchy gives A²≥nβ²/(2K) for any β>0 with xᵀSχ/n≥β. The odd orphan is covered independently of which site has the largest imbalance.

The program verifies a lower value for xᵀS₀χ/n and all adjacent differences of the lag coefficients L_d=Σ_i a_i a_{i+d}(x_iχ_{i+d}+x_{i+d}χ_i). For h≤min(L_d−L_{d+1}), the raw perturbation contributes at least hq/(2n) to the normalized test. Expanding the two scale factors at S₀ gives the linear term n⁻¹Σ_i y_i H_i with H_i=x_i(S₀χ)_i+χ_i(S₀x)_i. The finite checker verifies nonnegative mean bounded above by μ and standard deviation bounded by γ. It uses variance about .45 as an upper bound. With s≥Σy_i² and Σy_i≥−m₋, this costs at most μm₋/n+γ√(s/n). One may take m₋=t m(TV(a)+a_edge)q+(r_max s+m²q)/2 where t bounds |y_i|. The quadratic term at S₀ costs at most .501 M s/n since the vectors are odd.

On the same odd subspace ‖E‖op≤√(25.55q/n). The remaining two linear terms at E, plus the quadratic term at E, cost at most

    √(25.55q/n) [(M+√K)√(s/n)+Ms/n].

These inequalities give β explicitly for each order and each orphan. Finally, with m=floor(n/2), F_0=1 and D_j=F_j/(2m−2j−1), F_{j+1}=F_j+D_j, the normalized permanent is at least max_j {F_j−jD_j+D_j A²/(1+D_j)}. Every expression in the comparison is evaluated with outward rational bounds. This treats the integer cut values, signed lag transfer, moving scales and odd orphan for the same test vector.
