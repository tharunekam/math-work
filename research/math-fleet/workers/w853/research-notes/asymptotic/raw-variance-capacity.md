# Pricing the capacity against the actual variance of a band permutation

Let X=J−S₀, where J_ij=1/n. Write T=S₀+E for the naturally scaled relabelled matrix, V=diag(v_i) for its exact further symmetric scaling, S=VTV, 1+y=V1, and b=T1−1. The scaled permanent comparison has capacity factor ∏v_i^(−2). The profiles and relabelling are invariant under reversing the path, so y belongs to the even subspace.

Since n=(1+y)ᵀT(1+y), the identity −2Σy_i=Σb_i+2yᵀb+yᵀTy holds without a Taylor remainder. Taylor's theorem for −2log(1+t) gives −2log(1+y_i)≥−2y_i+y_i²/vmax² for vmax≥1 and 0<v_i≤vmax. On the even subspace S₀≥−.235 I, and ‖E‖op≤√(25.587q/n) as well as ‖E‖op≤‖E‖_F. Hence, if κ=vmax^(−2)−.235−upper(‖E‖op)>0, completing the square proves

    log ∏v_i^(−2) ≥ Σb_i − ‖b‖₂²/κ.

The established raw row forcing gives ‖b‖₂²≤34[.221q(q/n)^(2/3)+q/(6n²)]+50q²/n. In these finite orders and displacements the correction is small enough for the linear transport to retain its profile dependence.

Put δ_d=f(d)−d, P_d=Σ_{h≤d}δ_h, L=n²q, β_d=Σ_i a_i a_{i+d}, and γ_d=(2/n²)Σ_i(a_i a_{i+d})². Two exact separable quantities are Σb_i=2Σδ_d β_d/n²=2ΣP_d(β_d−β_{d+1})/n² and R=‖E‖_F²/q=Σγ_dδ_d²/L. They charge the same permutation simultaneously. The squared energy can be priced by a nonnegative or signed linear multiplier; for R in [r₋,r₊], a positive dual coefficient of R uses r₋ and a negative one uses r₊. Outward costs are verified using integral row/column assignment prices by taking the exact maximum of each row after column-price subtraction. The identity permutation belongs to the relaxed assignment domain, so the residual supremum is nonnegative and may be divided by the lower endpoint of the shell's energy. The checker also bounds R above by max γ_d.

For the local check one can retain the original variance variable z=‖S−S₀‖_F²/q. Since X and S−S₀ are centered, the representation of S−S₀ as the sum, after compression off constants, of VEV, the change VXV−X, and the compressed constant mode gives

    √(zq) ≤ vmax²√(Rq) + (2+t)√(.391s/n)+s/n,

where s≥‖y‖², t≥‖diag(y)‖op. The lower endpoint of each z bin therefore implies a rigorous lower bound for R. Price this constraint jointly with the linear natural capacity and signed first-cofactor lags. The program retains the larger of this corrected lower and the earlier capacity/cofactor lower in each bin.

For the direct Wick method the variance bins refer directly to R. Replace every applicable raw Frobenius upper by min(√(2·16.43q/n),√(r₊q)); the normalized nuclear trace of E is at most √n‖E‖_F, in addition to its earlier Fourier majorant. The natural supporting hyperplane for tr B² supplies its linear term exactly as in natural-schatten-tangents.md. The squared remainder obeys ‖S−S₀‖_F≥[vmin²√(r₋q)−(2+t)√(1.391s/n)]₊, now using the full natural squared-row bound for S₀ itself. This extra positive lower and the earlier raw second-trace certificate are both valid. Use their maximum.