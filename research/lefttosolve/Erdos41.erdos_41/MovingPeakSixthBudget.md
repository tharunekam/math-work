# Strict sixth-energy budget for every moving macroscopic Fourier peak

Let A_n be any n-site integer B₃ sets of diameter at most Dn³. Translating has no effect on |F_n(θ)|, where F_n(θ)=Σ_(a∈A_n)e^(2πiaθ). For each fixed ε>0,

    limsup n^(-3) ∫_{|F_n|≥εn} |F_n|⁶ dθ ≤ 2−1/(48D).

The bound survives the subsequent limit ε↓0. More strongly it applies to the sum of complete coherent profiles at any fixed number of moving spectral centers separated at the n⁻³ scale. The proof uses the finite nongap displacement envelope from `GapPalmEnvelope.md`. Ordinary one-point moment interpolation gives the upper bound 2 for total escaping sixth mass; here the strict margin concerns every macroscopic center collectively.

## Joint physical and phase coordinates

Pass to a subsequence, put N=n³, translate A_n into [0,DN], and choose k center frequencies θ_n=(θ_1n,…,θ_kn) such that N||θ_in−θ_jn||→∞ for i≠j. For each integer vector m pass along a common subsequence on which N times the signed representative of m·θ_n modulo one either converges to a finite λ_m or escapes in absolute value. The finite class Λ is an additive subgroup of Z^k and λ is additive there. Extend λ to a linear form m·c on R^k, using a basis for this free abelian subgroup. Let H⊂T^k be the annihilator of Λ.

In the coordinates (d/N, dθ_n−cd/N) the normalized integer grid measure N⁻¹Σ_(d∈Z)δ converges vaguely to Lebesgue×normalized Haar on R×H. Indeed against a compact smooth test in the first coordinate and a character m in the second, the finite class is an ordinary Riemann sum with phase tending uniformly to one. In the escaping class, partial summation bounds the oscillating grid average by O_test(1/[N||m·θ_n−m·c/N||]), tending to zero. Stone–Weierstrass then gives all compact continuous tests. The row probability measures supported on the selected n sites have a weak limit μ on [0,D]×H, since for every m∈Λ its phase character tends uniformly to one at all sites. Thus this assertion holds even for the singularly sampled row, rather than following only from convergence of its ambient grid.

Let ν=μ*μ̃ on the product group G=R×H. At grid position d the fourfold convolution of the proper signed difference measures has weight R(d)/n⁴. Apart from zero and the n(n−1) realized displacements, the multiplied finite bound is R(d)/n≤4D/(2D+|d|/N). The exceptional contribution has total mass O(1/n), as proved in `GapPalmEnvelope.md`. Consequently

    ν*ν̃ ≤ [4D/(2D+|x|)] d x dHaar_H.

A nonnegative approximate identity gives ν an L² density on G with squared norm at most 2. Its autocorrelation C(x,h) is continuous, so the same upper applies pointwise. Use Plancherel and inversion for the absolutely integrable Fourier transform |ν̂|² of C. As ν̂=|μ̂|², the total energy over the discrete dual of H is

    Σ_(γ∈Ĥ) ∫_R |μ̂(ξ,γ)|⁶ dξ = ∫ C dν
      ≤ 2 − [2/(3D)] E|X−Y| ≤ 2−1/(48D).

Here X,Y are independent physical coordinates of μ; E|X−Y|≥1/32 follows from the translated endpoint diameter theorem. The more elementary one-interval three-sum bound gives the alternative strict upper 2−1/(216D).

The selected k coordinate characters are distinct on H because e_i−e_j∉Λ. Their Fourier profiles agree, after a harmless translation in ξ by the shear, with locally uniform limits of n⁻¹F_n(θ_in+ξ/N). Indeed the integrands are continuous on the compact support, and differentiation in ξ is uniformly bounded by 2πD. Summing all k complete profiles is bounded by the full displayed sum. For fixed q and all θ_i=i/q this simultaneously bounds all rational major arcs, independently of q.

## Cover of the superlevel set

For any B₃ set ∫|F_n|⁶≤6n³ by multiplicities of unordered triples. Its derivative after centering is at most 2πDn⁴. Every peak ≥εn therefore keeps amplitude ≥εn/2 across a neighborhood of radius c_(D,ε)/N. A maximal N⁻¹-separated collection of peak points consequently has at most C_D(ε) elements. The corresponding intervals of radius 1/N cover the superlevel set. Along a limsup subsequence stabilize the number of intervals, then group their centers when their mutual distance times N stays bounded. (Take a preliminary subsequence so each pair has a finite limit or diverges.) Every cluster is contained in one bounded rescaled interval and different clusters separate. Nonnegative local integrals are bounded by the sum of the complete coherent profiles just proved. This establishes the superlevel inequality.

A remaining analytic gap for arbitrary escape is the contribution of amplitudes |F_n|/√n→∞ but |F_n|/n→0. The two-nearby-rank bound in `NeighborRankSixthBudget.md` controls the full tail at at least one of the two ranks.

