# Exponential concentration for affine residue tests on a single site

Let A be an n-site ordinary B₃ row of diameter R. Fix K pairwise coprime integers qⱼ≥2. At coordinate j choose a unit multiplier and any cyclic interval Iⱼ⊂Z/qⱼZ of density δⱼ=|Iⱼ|/qⱼ. Define Xⱼ(x)=1_{uⱼ x∈Iⱼ}−δⱼ. Arbitrary signs can be incorporated by replacing intervals by their cyclic complements. No common residue inclusions on A are assumed.

For 1≤r≤K let M bound the product of every r selected moduli, and put

    B₄=24R/n³+2M/n²,            B₆=6(3R+M)/n³.

For either h=4 or h=6 and any 0<ε≤1, a uniform site x∈A satisfies

    Pr(|Σⱼ Xⱼ(x)|≥εK) ≤ 2 Bₕ^(1/h) exp[−εʰ r/(2·40^(h−1))].                    (1)

In particular, under any fixed cubic price R≤Dn³ and M≤n², the quartic estimate has an exponentially small exceptional fraction as r→∞. The sixth-order estimate permits M≤n³. These estimates allow different sites to obey unrelated combinations of the prescribed interval tests. If every site of a host is exceptional, applying (1) directly to an arbitrary B₃ subrow gives an upper bound on its size with no standalone bound on the host's physical density.

For a chosen collection J of r axes let P=∏_{j∈J}qⱼ≤M and let μ denote the actual law of a uniform A-site on Z/PZ. Its finite Fourier coefficients satisfy Σ|μ̂|⁴≤B₄ by the physical discrepancy count in `HereditaryResidueSieve.md`. Also Σ|μ̂|⁶≤B₆: every residue of the sum of three A-sites has at most 6(⌊3R/P⌋+1) ordered preimages, since each integer sum has at most six. Multiplying this bound by the total n³ and applying finite Parseval proves the assertion. The modular count endpoint is present in `ResidueMoments.lean`.

Let v=h/(h−1). For |t|≤1 write Y=e^{tX} for a single uniform coordinate. Its mean is ≤exp(e t²/2), by E X=0, |X|≤1 and Taylor's formula with remainder. Its nonprincipal Fourier coefficients are those of 1_I multiplied by e^{t(1−δ)}−e^{−tδ}, of magnitude ≤e|t|. The cyclic-interval Fourier estimate 1/(2 min(k,q−k)) gives Σ_{k≠0}|1̂_I(k)|ᵛ≤2^(1−v)(1+1/(v−1))≤6. It follows that ‖Ŷ‖ᵥ≤exp(20|t|ᵛ) for both exponents: the v-th power of the norm is at most exp(v e t²/2)+6eᵛ|t|ᵛ, and e/2+6eᵛ/v<20. The unit permutation leaves these norms intact.

CRT factorizes the Fourier coefficients of ∏_{j∈J}Yⱼ. Finite Hölder against μ gives E_A exp(tΣ_{j∈J}Xⱼ)≤Bₕ^(1/h)exp(20r|t|ᵛ). Average over the uniformly chosen r-subsets. For each x, Jensen's inequality bounds exp(t(r/K)Σ_{j=1}^K Xⱼ(x)) by this subset average. Exponential Markov with t=(ε/40)^(h−1) gives the positive tail in (1). Use −t for the other tail.

The power h reflects the information contained in the single h-th Fourier moment. On any product of large distinct prime cyclic groups take the independent law with coordinate density 1+2η cos(2πx/q), 0<η<1/2. Its exact h-th Fourier sum is (1+2ηʰ)^K. For the half-circle interval centered at the cosine maximum the mean shift is bounded below by cη as q→∞, and independence makes the averaged shift concentrate. Taking K≫η⁻² and then η→0 rules out an exponential cost with deviation power strictly smaller than h from the h-th Fourier sum alone. This test distribution is an analytic comparison for the moment estimate.
