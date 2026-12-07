# Sixth-power mass survives signed recoding with finitely many colours

Let a finite set of integer sites be partitioned into m colours. For real weights w_a write F_i(t)=∑_{a in colour i} w_a exp(2πiat) and F=∑_i F_i. Independently for each colour choose a sign ε_i, a centre c_i∈ℤ, and a tag u_i. Assume the m tags give an ordinary B₃ set modulo M, so the residues of their unordered three-sums, including repeats, are distinct. For instance use distinct B₃ tags in [0,T] and take M>3T. Replace each site of colour i by

    y_a = M ε_i(a−c_i) + u_i.

Write Y(t)=∑_a w_a exp(2πiy_at). For every real t the exact identity is

    (1/M) ∑_{l=0}^{M−1} |Y((t+l)/M)|⁶
      = 6 (Σg_i)³ − 9 (Σg_i)(Σg_i²) + 4 Σg_i³,       g_i=|F_i(t)|².       (1)

Consequently the left side is at least c_m |F(t)|⁶, where

    c_m=(6m³−9m²+4m)/m⁶.

The constant is optimal as a function of the permitted number of colours. It applies to arbitrary centres, including centres moving with the finite witness, and to individual choices of signs for each colour. The original sites do not have to form B₃ for the analytic identity. When used with the folding construction in FiniteCenterFolding.md the image itself is ordinary B₃.

## Pointwise identity and sharp lower bound

At (t+l)/M the contributions of colour i have the form z_i exp(2πiu_i l/M), where |z_i|=|F_i(t)|. The weights are real, so a change of sign replaces F_i(t) by its conjugate, preserving its magnitude. The other factors have modulus one. Expanding the cube and averaging its squared magnitude over l kills the cross-terms between distinct tag multisets by cyclic orthogonality. A multiset of tag multiplicities n_i, with Σ n_i=3, contributes

    [3!/∏ n_i!]² ∏ g_i^(n_i).

This is also the sixth moment under independent uniform circle phases on the m coordinates. Summing the three multiplicity types gives (1). Its value E(z) only depends on the unordered list of magnitudes. On nonnegative coordinate vectors E is convex, since it is an average of sixth powers of absolute values of linear forms. Average all permutations of the vector (|F_i(t)|)_i. The resulting vector has each entry (Σ |F_i(t)|)/m. Convexity and permutation invariance show that E is at least c_m (Σ |F_i(t)|)⁶, which implies the asserted bound. Equality occurs for equal amplitudes with aligned original phases, for example at zero with m equal nonempty colour populations and all weights one.

## Uniform integrability and the original concentration question

For any measurable circle set V and multiplication map π_M(θ)=Mθ modulo one, disintegration of Haar measure gives

    ∫_{π_M⁻¹(V)} |Y(θ)|⁶ dθ ≥ c_m ∫_V |F(t)|⁶ dt.

The preimage has exactly the same measure as V. Hence failure of sixth-power uniform integrability on a sequence of original rows, with any fixed normalization shared between F and Y, survives every such recoding with a bounded number of colours. The inequality holds even if M tends to infinity, the centres vary, and each witness uses its own partition.

In fact the sixth powers of the outputs are uniformly integrable if and only if the family of sixth powers of all the corresponding single-colour polynomials is uniformly integrable, provided m is bounded. In one direction (1) dominates Σ_i |F_i|⁶ and one integrates on π_M⁻¹(V). In the other, pointwise |Y(θ)|⁶≤m⁵ Σ_i |F_i(Mθ)|⁶. Composition with π_M preserves the distribution of each modulus, so it preserves uniform integrability even when M varies.

If a genuine B₃ row had n≥c X^(1/3) sites in [0,X] at every large X, take n^(-1/2) times its counting polynomial. On |t|≤1/(12X) every original summand has real part at least cos(π/6). These shrinking intervals carry a uniform positive amount of its sixth-power mass since n³/X is bounded below. Formula (1) transfers this mass to the union of the corresponding grid neighbourhoods for every bounded-colour signed recoding. It explains precisely why introducing a fixed palette of translated or reflected pieces cannot restore sixth-power uniform integrability for such a candidate. It does not exclude the candidate itself. The exact native convolution and L³ bounds in PositiveNativeSpectrum.md describe a separate positivity constraint.

The executable regression computes the cyclic average by exact Gaussian-integer coefficient orthogonality. It checked 440 choices of signed and phase-modified coefficients and verified equality in the sharp bound for each of eleven palette sizes.
