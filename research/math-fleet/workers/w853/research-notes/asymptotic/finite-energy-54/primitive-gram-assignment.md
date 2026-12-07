# Pricing the row-sum penalty on the exact-energy assignment graph

Let a be the positive symmetric natural scaling at order n, in the convention that the natural stochastic entry is aᵢaⱼ|i−j|/n². Let f permute the positive distances, δ_d=f(d)−d, L=Σδ_d², q=L/n². For 1≤d<n define W_{id}=aᵢ(a_{i−d}+a_{i+d}), with indices outside the matrix omitted. The vector of row sums of the scaled perturbation has components bᵢ=Σ_d W_{id}δ_d/n². Its value at interpolation time t is tb, so any squared-norm bound below applies along 0≤t≤1.

For m=n−1 write P_d=Σ_{j≤d} δ_j. Every P_d is nonnegative, since the smallest sum of d distinct positive labels is d(d+1)/2. Also P_m=0 and ΣP_d=L/2, by summing the primitives and using Σf(d)²=Σd². Summation by parts gives n²b=Σ_{d<m}P_d(W_d−W_{d+1}).

Compute symmetric integer bounds G_de≥u〈W_d−W_{d+1},W_e−W_{e+1}〉 with u=10⁶. The natural trial scales are enclosed multiplicatively by 1000001/1000000. Using the trial products, enclose each W difference in intervals rounded outward to 10⁻³ and sum the upper endpoint of each interval product. For each d let t_d be the maximum of zero and the G_de with e distinct from d and m−d. Define

    k_d = 2(G_dd−t_d) + max(0,2G_d,m−d−t_d−t_m−d)

when m−d differs from d, and k_d=2(G_dd−t_d) otherwise. Then

    2u n⁴ ‖b‖² ≤ S(f) = Σ_{d<m} (k_d P_d² + L t_d P_d).

Indeed, first charge t_d P_dΣ_e P_e in each row. Its diagonal overcharge has the exact diagonal correction above. For complementary distances there remains a combined cross coefficient 2G_d,m−d−t_d−t_m−d. Discard it when negative, and otherwise apply 2P_dP_e≤P_d²+P_e². Positivity of the P_d makes each ordinary off-diagonal charge valid.

After the first d labels have been assigned, all used columns below the active bit mask are determined and the mask itself records the remaining used labels. Their total sum less d(d+1)/2 is P_d. Thus S is an additive score on the exact-energy directed graph. We use a rounded integer charge E_d=ceil(5(k_d P_d²+L t_d P_d)/(6n²)). With H=Σ E_d, the preceding inequality implies ‖b‖²≤3H/(5n²u). This rounding applies with either sign of an individual k_d.

The existing outward raw-variance weights satisfy Σ w⁻_dδ_d²≤uLR≤Σ w⁺_dδ_d². For each integer s on a finite price grid let T_d=ceil(s w_d/4), using w⁺ for nonnegative s and w⁻ otherwise. For an additive lower slope profile c, take

    M_s(c)=max_f Σ_d (−2c_dδ_d + E_d + T_dδ_d²)

over the exact energy L. The zero profile is included. If R belongs to the closed interval [x/u,y/u], put v=x for s≥0 and v=y otherwise. Then H≤M_s(0)−sLv/4. Furthermore, at any cell where its certified curvature κ≥3/5,

    u (2Σ c_dδ_d/(uL) − ‖b‖²/(κq))
      ≥ floor((sLv−4M_s(c))/(4L)).

For the second inequality, uL‖b‖²/(κq)≤H. This prices the row-sum loss and the favorable band slope of the same permutation. Take the best bound from all s. The H bound applies with no curvature prerequisite. Substitution into the existing stochastic-scale enclosure, capacity slope and joint second-moment slope preserves their original normalizations. Empty intervals are recognized only when a nonnegative quantity is forced strictly below zero.

The independently reproducible inputs for order 54 are its own calibrated scales, lag rows, assignment profiles, exact natural permanent, and finite degree bounds. The graph has the same states and exact energy equality as the published energy verifier. All matrix interval products, rational endpoints and acceptance comparisons are outward. The dynamic program checks an integer magnitude limit for each score and for every possible partial sum.

For the conditional handoff, initially suppose the local comparison has failed and has therefore imposed a raw slope upper bound 2Σh_dδ_d≤gL on the same permutation. For any integer p≥0 add ceil(−2p h_dδ_d/4) per edge to the maximized score. Add p g L to the numerator of the H upper bound before dividing by four, and subtract it from the numerator of the corrected gain lower bound. These signs follow directly from the assumed upper bound on h. An interval containing several possible local bins uses their largest g. The four endpoint tests in the verifier use non-strict raw inequalities. A final direct comparison with its integer natural upper endpoint is strict.

At the one exceptional energy, a second version uses κ₀=13/20, with E_d=ceil(10(k_d P_d²+Lt_d P_d)/(13n²)). It gives ‖b‖²≤13H/(20n²u) and uL‖b‖²/(κq)≤H whenever the test individually proves κ≥13/20. The bounds at 3/5 remain available on every cell that proves that weaker curvature. The dense local partition at L=62 uses steps of .001 between .300 and .650 in stochastic variance, and lower raw-variance cuts in steps of .005 for the scale enclosure. These are two different variables. Its original local assignment coefficients use the previously verified, wider scale enclosure and remain valid throughout each smaller cell.
