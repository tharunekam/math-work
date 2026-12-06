# Joint displacement and cofactor certificate for orders 80–89

For a permutation f of 1,…,n−1 put δ_d=f(d)−d, L=Σδ_d² and q=L/n². Its prefixes P_d=Σ_{h≤d}δ_h are nonnegative, and ΣP_d=L/2. Write a_i=n u_i(0), the natural positive diagonal scaling, and V=diag(v_i), where v_i=u_i(1)/u_i(0). Put s=Σ(v_i−1)² and G=S−S₀ for the signed difference between the doubly stochastic endpoints. Set z=‖G‖²_F/q. Only a nonidentity f is considered, so q>0.

Suppose along the full straight-line interpolation v_min≤u_i(t)/u_i(0)≤v_max. For each site take b_i≤v_min a_i and b=min b_i. The integrated capacity gain is bounded below by (2/n²)Σ P_d(2b b_d−b²), by the two-sided endpoint transport inequality in the mixed-capacity proof. The exact natural first-cofactor arrays give h_d,g_d,o_d for the total lag increment, its gradient norm and its operator norm. In the order-100 signed first-cofactor comparison, the signed normalized stochastic derivative is at least

    −R s + n⁻² Σ_d P_d(h_d−2g_d√s−o_d s).

Here h_d is itself a certified lower bound, and R is the certified natural weighted cofactor operator bound. Use the same scalar surrogate on the right throughout. Its absolute value divided by q is ≤R s/q+(max |h_d|+2 max g_d√s+max o_d s)/2. The checker verifies |h_d|≤.471 in every supplied row. One can lower the braces to the proposed power-of-ten grid because every P_d is nonnegative.

Let C_d=2b b_d−b²+(h_d−2g_d√s−o_d s)/2 and F_d=Σ_{h≥d}^{n−2} C_h. The capacity and the band term of this stochastic derivative together are at least 2Σ F_d δ_d/n². The following cost lets the same permutation govern that bound and the nonlinear matrix error. For image k of lag d put

    K_{dk}= (2/n²) Σ_{i≤n−d} a_i² a_{i+d}² dist(d,[v_min² k,v_max² k])².

The signed endpoint entry is a_i a_j(v_i v_j k−d)/n². Hence Σ_d K_{d,f(d)} ≤ n²‖G‖²_F = zL. For t≥0 and any λ, bound every permutation sum of −2F_d(k−d)−tK_{dk}+λ(k−d)² by P. For a Frobenius bin z≤z_u this proves the dimensionless combined gain ≥λ−t z_u−P/L. In a q-shell use the smallest possible L in the last term since identity gives P≥0. Scaled integer costs round every K down, and every band point with |d−k|>n√q_high is impossible. For any proposed column prices ψ_k the sum of the row maxima of cost−ψ_k plus Σψ_k is a rigorous assignment upper bound. The implementation checks these sums in integers over all allowed pairs; Hungarian optimization merely proposes prices.

To control the logarithm take E for the certified nonlinear adverse remainder divided by q and p=.483 z_low for a guaranteed nonnegative quadratic contribution in the same units. If x is the signed lower surrogate for the stochastic first variation after division by q, the permanent ratio on the stochastic side is ≥1+q(x−E+p). With |x|≤d this gives |x−E+p|≤D=d+max(E,p). Taylor's inequality on [−qD,qD] gives a further downward cost in normalized log units qD²/[2(1−qD)]. The checker adds this cost separately, keeping the joint capacity/derivative benefit of the assignment. For small q where the joint estimate is unnecessary it directly uses the negative derivative bound. The interval calibrations for s,v_min,v_max are verified in every cell against the wider shell fed to the assignment optimizer.
