# At least one percent of the opposite excess range is paid in each row

For arbitrary finite supports in a positive stationary counterexample with max(A,B)≤3, the two excess-resource costs satisfy

    W_A > (B−1)/100,          W_B > (A−1)/100.

In particular both W costs exceed 1/400 because (A−1)(B−1)>1/2. This strengthens STATIONARY_RESOURCE_FLOOR.md using monotone missing-face budget constraints and disjoint resource allocations after trimming.

Put α=B−1 and assume W_A≤α/100. Delete all A vertices whose excess is at least 2α/3. Write a for the remaining A mass and ε for the B outgoing mass deleted. Split W_A=W_hi+W_lo according to whether its A vertex was deleted. Then ε≤3W_hi/(2α), retained excess T′_A≤3W_lo/α and retained excess second moment E′_A≤2W_lo. These follow individually from W_A=Σ p_i e_i(α−e_i). Moreover a≥1: by the edge identity and Z≤1/2 one has A−T_A/α≥1+1/(2α), while the deleted mass s obeys αs≤T_A+ε. Since 3W_A≤α, the asserted lower bound on a follows. Also a≤3.

Use the notation and absolute pseudo-mass row margin F>33/100 of STATIONARY_RESOURCE_FLOOR.md. The induced missing budget is M′≤M. For every surviving vertex its missing marginal satisfies M′_v≤M_v and its incoming residual satisfies I′_v≥I_v, because all removed residuals vanish and any changed remaining residual increases. More precisely the retained A excess may be charged against the original I_i≤Z_B. Each B excess may use its induced I′_b. Thus the selected-face completion argument gives

    8Q′ ≤ 8M′+8Σ_v p_v e′_v M′_v
        ≤ 2Z−3D+6Z_B T′_A+6J′_B.

Here stationarity is invoked for the original graph to get 8M_v≤6I_v. No marginal error or change in score enters this particular upper bound.

The exact induced row identity bounds S′_B/a from below by L+W′_B/a−(1+1/a)ε, as in the preceding proof. The tangent cost for its fourfold square is at most (64/3)ε. Indeed L≤1 and W′_B/a≤B(a−1)²/(4a)≤3(a−1)²/(4a). On 1≤a≤3,

    [1+3(a−1)²/(4a)](1+1/a) ≤ 8/3,

because the cleared inequality is (a−3)(9a²−2a−3)≤0, with 9a²−2a−3=9(a−1)²+16(a−1)+4>0. The other errors in the row inequality are bounded by (4Z_A+6Z_B)T′_A+2aE′_A≤3T′_A+6E′_A. Applying the same resource Young inequality to J′_B yields

    F ≤ (64/3)ε+3T′_A+6E′_A
      ≤ (32/α)W_hi+(9/α+12)W_lo
      ≤ (33/α)W_A ≤ 33/100.

The penultimate step uses α≤2. This contradicts the strictly larger Bernstein margin. Swap the parts for the second assertion. The proof uses the exact row identity and original stationary first derivatives. The Hessian bound on pairs is unnecessary for this strengthened conclusion.

Run `node verify_stationary_resource_percent.mjs` in the same directory as the preceding resource-floor packet and the one-sided-three Bernstein data. The replay verifies the prior checker source pin, reruns the 33/100 margin certificate, and directly tests the disjoint high and low charges and monotone cover bound, restoring any original stationary marginal error in arbitrary graph examples.
