# Every distance permutation at orders 110 through 119

Let Dᵢⱼ=|i−j|, Aᵢⱼ=f(|i−j|), f(0)=0, where f permutes the n−1 positive distances, and q=Σ_d(f(d)−d)²/n². The comparison is log(per A/per D) ≥ q/256. The computation takes the exact natural normalization table and the complete two-sided lag data at each order as inputs. A nonidentity permutation has q≥2/119²>.000010.

## Natural first derivative

Write aᵢ=n uᵢ for the natural scaling, S₀ᵢⱼ=aᵢaⱼDᵢⱼ/n², vᵢ=uᵢ(f)/uᵢ, y=v−1 and s=‖y‖₂². Let Cᵢⱼ be the ordinary deletion permanent of D and P=per D. Put Gᵢⱼ=n²Cᵢⱼ/P−aᵢaⱼ and Rᵢⱼ=DᵢⱼGᵢⱼ/n². The exact first derivative of the normalized stochastic permanent relative to its natural value is the inner product of the scaled first-cofactor matrix with S−S₀. Centering the matrix of first cofactors by subtracting the constant matrix one preserves this inner product because both stochastic matrices have total mass n. Each row and column of R sums to zero by Laplace expansion and stochasticity.

Let H_d equal G on the two diagonals at distance d and zero elsewhere. The inner product is

    yᵀ R y + n⁻² Σ_d (f(d)−d) vᵀH_d v.

Set P_d=Σ_{j≤d}(f(j)−j). These prefix sums are nonnegative by rearrangement, P_{n−1}=0 and Σ_d P_d=n²q/2 by preservation of sums and sums of squares. Abel summation replaces the second expression by n⁻²Σ_dP_d vᵀ(H_d−H_{d+1})v. The complete signed-lag certificates verify ‖R‖≤.010, 1ᵀΔH_d1≥−.600, ‖ΔH_d1‖₂≤.100 and ‖ΔH_d‖≤.400 on every order and lag. Thus the adverse derivative divided by q is bounded by .010 s/q + (.600+.200√s+.400s)/2. Each rational interval feeds its upper s and lower q into this bound. The exact natural permanent in each lag record must equal the integer in the separate normalization table.

## Higher terms and endpoints

The two-colour Wick estimate and low-degree signed Taylor remainder are those in cutoff-120.md. The centered coefficient estimate in centered-esp-angular.md gives |e_k(z)|² ≤ 2.483 binom(n,k) after Σz=0 and Σ|z|²=n, for all k in these dimensions. Use this bound in the spectral tails, including the geometric envelope for all subsequent terms. Single-row and full-matrix moments in the direct estimate are verified for each upper displacement and two-sided scale interval. For k>j one can use the jth absolute moment times the peak entry bound to the power k−j. Each use of a moment certificate tests the entire displacement and scale interval.

The static capacity and the medium/small exponent floors use permutation-dual-capacity.md. The verifier recomputes its two independent rearrangement bounds, scale comparisons, spectra, finite natural moments and exact F₀ interval [1.191,1.1921]. The 313 Taylor cells span [.000010,.022]. The direct stochastic-permanent comparison covers [.022,.126] and the capacity shelves span [.126,.455] and above. Every cell reserves q/256 for the final comparison. Run `node cutoff-110.js natural-profile/profile.json` from the asymptotic notes directory. The entry point loads the six already preserved full lag records and computes any remaining record by the exact dense first-minor algorithm. It also compares all four bounds to the independently archived gate panel. An optional second argument names a complete local full-row cache.
