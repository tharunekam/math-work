# All moving compact abelian phase tags in the integer four-site model

There is a single choice of the integer row A in [IntegerFourSiteSignedModel.md](IntegerFourSiteSignedModel.md) for which the following assertion holds simultaneously for every compact metrizable abelian group G, every sequence R_i→∞ and every sequence of homomorphisms φ_i:ℤ→G.

Consider the phase-tagged integer counting measures R_i^(−1/3)Σ_(a∈A)δ_(a/R_i,φ_i(a)). Given any of their vague limits, pass to a further subsequence on which the tagged full lattice R_i^(−1)Σ_(n∈ℤ)δ_(n/R_i,φ_i(n)) also converges. Its limit is Haar measure λ_H on a closed subgroup H⊂ℝ×G, normalized to project to ordinary Lebesgue measure. The limiting vertex measure of A is supported on H and has signed and ordinary triple convolutions at most 2λ_H. The ordinary physical row remains Sidon, avoids all nontrivial equal triple sums on four or fewer sites, and satisfies A(X)≍X^(1/3).

This includes a fixed joint tag of all finite cyclic residues in the profinite integers and slope tags changing at every scale. The theorem asserts inequalities for the limiting tagged convolutions. It makes no claim of exact B₃ uniqueness at individual integer sites.

## Haar lifts of physical measures

For a closed subgroup H as above write K={z:(0,z)∈H}. The fibre H_x above any x∈ℝ is a coset of the compact subgroup K. Let m_x be its translated Haar probability. For any locally finite positive measure τ on ℝ form

    Lift_H(τ)(B) = ∫ m_x({z:(x,z)∈B}) dτ(x).

The compact coset integrals of continuous tests depend continuously on x. One can see this by compactness of G: any limit of lifts along x_i→x is Haar on a limiting coset contained in H_x, hence is its unique Haar probability. Thus the displayed integral defines a Radon measure. Also m_x*m_y=m_(x+y), reflection sends m_x to m_(−x), and Lift_H(dx)=λ_H. It follows that Lift_H commutes with positive convolution and reflection wherever the physical convolutions are locally finite. These lifts are compatible with continuous compact-group quotient maps, since such maps push Haar probability to Haar probability on the image. In the product case H=ℝ×G, the lift is simply τ⊗m_G.

The tagged full lattice limit and its Haar property can also be obtained from the elementary closed-subgroup argument in [MovingPhaseFiveWitnessTangents.md](MovingPhaseFiveWitnessTangents.md): approximate a support element by tagged lattice elements, pass lattice translation invariance to the limit, and use the ordinary Riemann sums for the real projection. We identify the conditional fibres explicitly below.

## One simultaneous concentration event

Use the shells, probabilities p_a, scales R_j=4096ʲ, n_j=R_j^(1/3), and jitters of width h_j=R_j/(j+1) from the integer construction. Let I_a be the independent inclusion indicators before four-site deletions. For every complex continuous function f on [1,4], almost surely

    sup_(t∈ℝ/ℤ) n_j^(−1) |Σ_(a in shell j) (I_a−p_a)f(a/R_j)e(ta)| → 0,   (1)

where e(v)=exp(2πiv). For fixed f bounded by M and fixed t, the centered real and imaginary summands are bounded by 2M and the total variance is ≤M²c n_j. Bernstein's inequality gives probability O_f(exp(−c_f n_j^(1/3))) for fluctuations larger than n_j^(2/3). Take a grid on the circle of mesh at most R_j^(−2). A union bound over O(R_j²) frequencies is summable in j. On the event of the scalar shell count law, the Lipschitz constant of the expression before normalization in t is O_f(R_j n_j), so the remaining interpolation error after dividing by n_j is O_f(R_j^(−1)). Prove this first on a countable uniformly dense family of f and then extend by uniform approximation, since Σ_a |I_a−p_a|=O(n_j). This one event does not involve G or any chosen phase sequence.

## The frequencies that remain visible

For a sequence t_j∈[−1/2,1/2], the expected normalized shell sums with a continuous physical test f have two regimes after subselection.

* If R_j t_j→τ∈ℝ, then n_j^(−1)Σ p_a f(a/R_j)e(t_j a)→c∫ f(x)e(τx)dν(x). This uses the vanishing relative jitter width and the fact that rounding errors are bounded.
* If R_j|t_j|→∞, the same normalized sum tends to zero. When t_j→0 the rounding error in the phase is O(|t_j|). Replacing f by its value at the original V∼ν costs o(1) by uniform continuity. Independence of the jitter reduces to the Fourier transform of fν at frequency R_j t_j times a factor of modulus at most one, and fν has Fourier transform vanishing at infinity by continuous approximation with finite exponential polynomials and the Fourier decay of ν. When |t_j| stays bounded away from zero, condition on V, and again replace the physical test by f(V). The expectation of e(t_j floor(R_jV+U_j)) over a uniform interval of length h_j has size O((1+1/|1−e(t_j)|)/h_j) by the geometric series, including its two partial endpoint cells. This tends to zero uniformly. Subsequences cover every case.

Equation (1) transfers the same descriptions to the random candidates uniformly over arbitrary choices of t_j. If the physical test varies uniformly to a limiting f, the mass bound permits the identical conclusion.

## Identifying the phase subgroup and the candidate lift

Write R_i/R_(j_i)→β∈[1,4096] after subselection. For every character χ of G let t_i(χ)∈[−1/2,1/2) represent χ(φ_i(1)) in exponential coordinates. By countability of the dual of a compact metrizable abelian group, take a joint subsequence such that R_i t_i(χ) has a finite limit τ(χ), or |R_i t_i(χ)|→∞, for each χ. The finite-limit characters form a subgroup L, and τ is additive on L. Indeed these centered representatives are o(1) for any two finite-limit characters.

For the full lattice, its limit tested against f(x)χ(z) is ∫f(x)e(τ(χ)x)dx for χ∈L, and zero otherwise. In the divergent case this follows first by summation by parts for compactly supported smooth f, with bound O_f(1/(R_i|1−e(t_i)|)), and then by uniform approximation. Equivalently K is the annihilator of L in G, and the coset H_x is defined by χ(z)=e(τ(χ)x) for all χ∈L. Such fibres are nonempty, for example by taking a cluster point of φ_i(floor(R_i x)). A character outside L has vanishing Haar average on K by compact abelian duality. These identities specify λ_H and every Lift_H(τ₀) by testing a physical function times a character. Finite linear combinations of these tests are uniformly dense on compact products.

Apply the shell calculation to the actual integer candidates at every fixed offset j_i+k. In a finite-limit character the physical frequency rescales precisely to the fixed test e(τ(χ)x) in the common R_i coordinates. In an infinite-limit character it still tends to infinity at each fixed offset and every such shell term vanishes. The low-offset geometric tail is uniformly summable and high offsets miss a compact physical test. Thus the tagged candidate limit is exactly

    Lift_H(c β^(−1/3)(x↦x/β)_# μ),

where μ is the critical Salem shell model. The actual row A survives a deletion from these candidates, so its tagged limit is a positive submeasure of the displayed lift. Positive convolution, reflection and the Haar-lift identities transfer the signed and ordinary physical caps asserted for that model to the tagged row, with the same constants. The original choice of c ensures both are at most 2. No probabilistic intersection over uncountably many phase sequences is used.
