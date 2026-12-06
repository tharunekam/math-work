# Profinite endpoint profiles with all-scale lower growth

The universal family in [SubfieldMomentProfiles.md](SubfieldMomentProfiles.md) admits a joint spatial and residue version. Use its h, γ, ρ, c and κ. There exists a single infinite B_h row with the asserted uniform power lower bound, exact lower logarithmic exponent γ and exact critical upper density c, for which every finite Borel measure on [0,1]×Ẑ dominated by κ times Lebesgue measure times Haar probability is a subsequential weak limit of

    X^{−1/h} Σ_{a∈A, a≤X} δ_{(a/X,a)}.

Integers in the second coordinate are mapped into the profinite completion by their simultaneous residues. In particular a single row of order three realizes all such joint profiles while growing at least as X^{2/11} at every sufficiently large height.

## Arithmetic in a single coordinate cell

At a quadratic-field stage choose a factorial modulus m tending to infinity sufficiently slowly that every fixed positive integer eventually divides it, and

    m log p = o(p^δ),   δ=2^{−(h−1)}.

For example take the largest factorial at most p^{δ/2}. Let b be the least multiple of m at least hp, and T,L the least multiples of m at least (h+1)(b²+p²) and (h+1)(T+b²+p²), respectively. These changes preserve the disjoint count intervals and all integer carry bounds. They give the same limiting value of pS/p^{2h}, where S=L b^{2h−3}, since b/p→h and T,L change by o(p²) relative to their indicated leading forms. All polynomial-scale upper and lower estimates of the two companion notes remain valid.

For a=i+jη, x(a) modulo m is just c_h, the ordinary representative in [0,p) of the subfield component of (i+jη)^h. Indeed every other term in the integer encoding is divisible by m. For fixed j this component is a monic degree-h polynomial P_j(i) over F_p. Uniformly in j and in the residue class r modulo m, the number of choices i∈F_p with [P_j(i)]_p≡r mod m is

    p/m + O_h(1+p^{1−δ} log p).

Here is a proof requiring no uniform prime selection in progressions. For any nonzero additive frequency t modulo p, apply repeated differencing to F(i)=exp(2πi tP_j(i)/p). The 2^{h−1}-st power of its absolute normalized mean is bounded by the average, over increments d₁,…,d_{h−1}, of the absolute normalized mean of the corresponding (h−1)-fold difference phase. At each round this follows from the exact identity |E_z f(z)|²=E_d E_z f(z+d)conj(f(z)) and Cauchy's inequality. The final phase is linear with coefficient t·h!·∏d_i. Its mean is zero unless some d_i=0, an event of probability at most (h−1)/p. This proves an O_h(p^{−δ}) bound on every normalized nontrivial Fourier coefficient of the distribution of P_j(i), independent of j. The ordinary representatives in the class r form an arithmetic progression in F_p. Its normalized indicator has Fourier l¹ norm O(log p) by the geometric series bound min(length,p/(2||k||)), where ||k|| is the distance from a frequency representative to pZ; multiplication by the nonzero common difference permutes the frequencies. The zero mode is 1/m+O(1/p). Fourier inversion gives the claimed count. In particular all classes in all j cells have (1+o(1))p/m candidates, with a uniform relative error.

## Thinning on space and residue cells

Retain the subfield-first growth skeleton and terminal reserve exactly as in the spatial construction. On each unrestricted j-cell entirely below X=floor(pS/2), and each residue r modulo m, request the integer nearest to X^{1/h} μ(I_j×[r]_m), capped at both the available number of sites and floor(ρp/m). Here [r]_m is the profinite congruence class and I_j is that cell's spatial projection. Domination by κ dt dHaar implies that the request before rounding is at most (ρ+o(1))p/m uniformly. The total normalized error from rounding is O(pm)/X^{1/h}=o(1), and all capacity losses sum to o(1); the uniform relative equidistribution estimate remains valid also for ρ=1. Across each cell at most ρp points are retained. On full-profile stages fill floor(ρp) per unrestricted cell, as in the spatial construction, to attain the exact c. The bottom skeleton contains o(p²) points, so its unrestricted residues do not affect the endpoint law.

Every continuous test on [0,1]×Ẑ can be approximated uniformly by one which depends on residues modulo a fixed integer and is uniformly continuous in the spatial coordinate. Since all such fixed integers eventually divide m and the spatial mesh vanishes, the sampled measures converge on every scheduled target. A countable dense set of dominated measures, with each target repeated and diagonal approximation, gives simultaneous realization for the entire family. The previous all-scale lower bound and the trough giving the matching lower exponent survive in every stage.

For the separate larger endpoint constants and density-one-host result, see the [affine Singer profile construction](https://github.com/tharunekam/math-work/commit/487fddf9e25a4744cbd8eda5ea25c3d87c738d88).
