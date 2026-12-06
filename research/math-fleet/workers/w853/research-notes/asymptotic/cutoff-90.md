# Every distance permutation at orders 90 through 99

Let Dᵢⱼ=|i−j|, Aᵢⱼ=f(|i−j|) with f(0)=0 and f a permutation of the positive bands, and q=Σ_d(f(d)−d)²/n². The comparison here is log(per A/per D)≥q/256. Every nonidentity permutation in these ten orders has q≥2/99²>.000010.

## Degreewise Taylor estimate

Use the exact natural normalized permanent interval [1.191,1.1923] and the individually checked lag bounds of cutoff-100.md. The natural scaling and trial now use edge cap 1.095, fourth trace .06528, odd residual .000045 and trial endpoint .422. The nonlinear remainder through each homogeneous degree is bounded as in degreewise-tensor-remainder.md. On a radius r≥1 use the finite positive covariance bound c(n,k)h_k(B₀+rC)/r² for the entire degree, taking the lesser of this and the existing nonpaired remainder. Each complete-coefficient bound applies on its own with the paired term included. The nonpaired bound may discard the paired remainder using its convexity. For the degrees after 20 sum the complete bounds through degree 99.

The positive moments used in k h_k=Σ tr(Qʲ)h_{k−j} are tr Q at j=1 and ‖Q‖²_F ‖Q‖_op^{j−2} at j≥2. The previous complex-circle construction majorizes Q=B₀+rC, with its signed operator and Frobenius estimates kept distinct. The c(n,k) values in the finite centered-ESP table are compared degree by degree to the checker. At larger q the radius choices 1.01, 1.10 and 1.25 can be better than a fixed multiple of q⁻¹ᐟ². Each is applied to a whole valid estimate at the relevant degree. The 351 small cells cover [.000010,.032] with minimum logarithmic slack .022608.

## Reflection cut

Let χ be +1 on the left half, −1 on the reflected right half and 0 at an odd center. For the doubly stochastic scaling S, set a_i=(Sχ)_i on the reflected row pairs, i≤m. The two-block Gurvits and relative-entropy inequality gives

    per S/(n!/nⁿ) ≥ 1 + Σ a_i²/n                            (n=2m),
    per S/(n!/nⁿ) ≥ 1 + (Σ a_i²−max_i a_i²)/(n−1)          (n=2m+1).

The stronger group-capacity theorem and its proof, including the odd remaining Bernoulli trial, are recorded on the worker branch at 9704be512f4e912716421eda9f4626de975ce924. Only the first positive correction is used here. In either parity, if −χᵀSχ/n≥a>2/N and n≥N, these bounds imply 1+(a−2/N)²/2. For the odd case apply Cauchy to the surviving (n−3)/2 terms after omitting the largest. Their sum of absolute values is at least na/2−1, since each |a_i|≤1.

For the integer cut computation put a_i now equal to the natural scaling coordinates n u_i(0) and define c_d=2Σ_i a_i a_{i+d}χ_iχ_{i+d}. The program cut-sign-geometry.js uses two-sided rational bounds at each signed term. It checks Σ d c_d/n³ ≤−.454 and c_d−c_{d+1}≤28.82. The raw scaled perturbation therefore costs at most 14.41q/n in the cut by nonnegative prefix summation.

Let T be the perturbed matrix with natural scales still attached, and let v be the true-to-natural scale ratios. Both χ and diag(v−1)χ are odd. On the odd subspace the operator norm of T is at most .501+√(25.550q/n), by the signed tensor estimate. Thus passing from T to diag(v)Tdiag(v) adds at most (.501+√(25.550q/n))(2√(s/n)+s/n) in the normalized cut, where s bounds ‖v−1‖₂². The three rational block cells cover [.075,.126] with adjusted lower bounds 1.195133, 1.1989731 and 1.2280144.

## Raw overlap and direct comparison

For rows i,j let m_i(d) be the multiplicity of distance d in row i. At threshold t at most t positive distances have f(d)≤t. Remove the one or two zero sites and the sites associated to those distances in either row. A lower bound on the number of remaining sites is n minus the number of zero sites minus the sum of the t largest values m_i(d)+m_j(d). Every remaining site has minimum distance image at least t+1 in these two rows. Sum the smallest natural scale coordinates of the required count and multiply by min(a_i,a_j)/n². Layer-cake summation over t gives a lower bound on their raw overlap. The least over every row pair and every order 90–99 is at least .281927117. Concavity of min gives the same uniform lower on interpolation segments.

The static argument retains this overlap even when the earlier profile-only floor becomes negative. It uses the true discrete assignment bound .630 for the raw variance at q≤.480. The tightened row-mass and signed operator arguments of cutoff-100.md otherwise apply. The direct assigned-moment cells cover [.032,.075], and the capacity shelves cover [.126,.455] before the universal comparison takes over. Run `node cutoff-90.js natural-profile/profile.json` in the asymptotic notes directory.
