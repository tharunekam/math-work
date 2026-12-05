# A weighted bound for spatial concentration at all dyadic resolutions

Let A be a finite B₃ set of integers in [0,L], with L an integer at least 1. Repetition is allowed in the B₃ condition. Put nonnegative weights wₐ on A and let μ = Σₐwₐδ₍ₐ/ᴸ₎. At each level j choose any partition of the line into half-open intervals of length 2⁻ʲ; its origin may vary with j. Write Cⱼ(μ) = Σᵢ μ(I)² over that partition. Then

    Σ₀≤ⱼ≤⌊log₂L⌋ 2ʲ Cⱼ(μ)³ ≤ 20250 L (Σₐ wₐ²)³.                         (1)

All the partitions and every choice of nonnegative weights are covered by the same bound. The terminal scale reaches the spacing of the underlying integer lattice. The argument applies to an interval of length L with an arbitrary origin after translating the integers.

## Sixth Fourier moment

Write F(t)=Σₐ wₐ exp(2π i t a/L). Its period is L. For an integer sum s, put dₛ=Σₐ₊ᵦ₊𝒸₌ₛ wₐwᵦw𝒸 over ordered triples. Each sum has at most six ordered representations, since the underlying unordered triple is unique. Cauchy-Schwarz within each sum gives

    ∫₋ᴸ⁄₂ᴸ⁄₂ |F(t)|⁶ dt = L Σₛ dₛ² ≤ 6 L (Σₐwₐ²)³.                      (2)

Thus the same argument works for arbitrary fixed weights on a subset of A, even if the subset is chosen after examining the row and its spatial concentrations.

## Positive kernel and the sum over resolutions

Set Tⱼ=2ʲ⁻¹, including T₀=1/2. The Fourier transform of the triangular frequency weight on [−T,T] gives

    ∫₋ᵀᵀ (1−|t|/T)|F(t)|² dt
      = T Σₐ,ᵦ wₐwᵦ sinc²(πT(a−b)/L),

where sinc(u)=sin(u)/u and sinc(0)=1. The right-hand summands are nonnegative. Two points in the same cell at level j differ by at most 1/(2Tⱼ) after normalization. For them sinc² is at least 4/π² by concavity of sine on [0,π/2]. Consequently

    Cⱼ ≤ π²/(4Tⱼ) ∫₋ᵀʲᵀʲ |F(t)|² dt.

Let B₀=[−1/2,1/2], and for k≥1 let Bₖ consist of frequencies with 2ᵏ⁻²<|t|≤2ᵏ⁻¹. The bands have disjoint interiors and length at most 2ᵏ. Write Eₖ=∫ᴮᵏ|F(t)|⁶ dt. Hölder on Bₖ bounds its second moment by 2²ᵏ⁄³ Eₖ¹⁄³. Therefore

    2ʲ⁄³ Cⱼ ≤ (π²/2) Σₖ≤ⱼ 2⁻²⁽ʲ⁻ᵏ⁾⁄³ Eₖ¹⁄³.

Young's inequality for sequence convolution bounds the ℓ³ norm of the left-hand sequence by (π²/2)/(1−2⁻²⁄³) times (ΣEₖ)¹⁄³. This factor is at most 15 using π²<10 and 2⁻²⁄³<2/3. For j≤⌊log₂ L⌋ all bands lie in a single period. Cubing and applying (2) proves (1), since 6·15³=20250. Moving the spatial partition separately at each level has no effect on the pairwise distance argument.

## Consequences for finite rows

For n unweighted points of total mass one, (1) has right side 20250 L/n³. Suppose L≤D n³. If Nⱼ is the number of occupied cells, Cⱼ≥1/Nⱼ by Cauchy-Schwarz. Hence

    Σⱼ 2ʲ/Nⱼ³ ≤ 20250 D.

Over the entire finite resolution range, the number of levels satisfying Nⱼ≤M 2ʲ⁄³ is at most 20250 D M³. In every interval of q levels, some level has Nⱼ/2ʲ⁄³ ≥ (q/(20250D))¹⁄³. The location of that interval is arbitrary within the finite range.

There is also a point-weighted version. For η>0 let bⱼ be the proportion of points lying in a cell of mass at least η 2⁻ʲ⁄³. Because Cⱼ is the mean of the mass of a sampled point's cell, η bⱼ≤2ʲ⁄³ Cⱼ. Thus Σbⱼ³≤20250D/η³ and the expected number of these dense levels in any block of q levels is at most (20250D)¹⁄³ q²⁄³/η.

Apply (1) to the weights n⁻¹ on points in any chosen subset S and zero elsewhere. If p=|S|/n and Nⱼ(S) counts occupied cells for S, then Σⱼ 2ʲ/Nⱼ(S)³≤20250D/p³, provided p>0. In particular take S to be the points in a dyadic parent interval at level h for a nested grid. At descendant depths d one obtains

    Σ𝒹 2ᵈ/Nₕ₊𝒹(S)³ ≤ 20250 D/(2ʰp³).

The upper limit in this sum is ⌊log₂ L⌋−h. A parent with p≥η2⁻ʰ⁄³ therefore obeys the same uniform estimate at every location and scale with constant 20250D/η³.

## Arbitrary compact limits of critical finite rows

Consider any weakly convergent sequence of normalized counting measures with n→∞ and L≤Dn³. The Fourier transforms converge at each fixed real frequency, and L tends to infinity as the number of distinct integers tends to infinity. Fatou's lemma on expanding frequency intervals gives ∫ℝ|F|⁶≤6D for the limiting probability measure. Applying the positive-kernel and convolution argument directly to the limit yields (1) over all j with right side 20250D. This argument also avoids boundary assumptions for the individual chosen interval partitions.

For every η>0, the proportion of levels j≤J at which the cell of a sampled point has mass at least η2⁻ʲ⁄³ tends to zero for almost every point of this limit. Indeed the expectation of this proportion is O(D¹⁄³ η⁻¹ J⁻¹⁄³). Markov's inequality and Borel-Cantelli at J=2ᵐ give the almost-everywhere assertion, then monotonicity of the cumulative count gives all J. A countable intersection handles every positive rational threshold, and hence every positive threshold. This conclusion concerns density in the resolution index. The estimate also forces Σⱼ 2ʲ/Nⱼ³<∞ for each nonzero compact probability limit. For example, a bound Nⱼ≤C 2ʲ⁄³(j+1)¹⁄³ at all sufficiently large resolutions is impossible by the harmonic series.

The weighted Fourier and packing inequalities above are mathematical derivations. The attached exact-integer verifier independently checks finite examples of (1) at moving grid origins and with nonuniform weights. No Lean proof or closure of the infinite Erdős problem is asserted here.
