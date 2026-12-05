# Fourier restriction and metric equidistribution of arbitrary integer B₃ tangents

These estimates concern all integer B₃ sets, including those with zero lower cubic density. Multiscale.md already derives the unweighted sixth-integral and Rajchman properties from positive triple capacity. The weighted estimates below yield arbitrary separated-frequency sampling and the quantitative metric discrepancy theorem. The finite estimate here permits an arbitrary collection of distinct frequencies, including long arithmetic progressions. The dissociated-frequency estimate and individual word applications are in DissociatedSpectrum.md and DigitFrequencyCorollary.md.

## A finite restriction inequality

Let A⊂{0,…,M−1} be B₃, and let m≥2. Write e(t)=exp(2πit). For every complex function g on A,

    ∑_{ξ mod m} |∑_{a∈A} g(a)e(ξa/m)|⁶
       ≤ 6m ceil((3M−2)/m) (∑_{a∈A}|g(a)|²)³.                         (1)

Orthogonality identifies the left side with m times the sum, over each residue t, of the squared modulus of the coefficient of t in the triple convolution of g. A residue has at most ceil((3M−2)/m) possible integer triple sums, and each sum has at most six ordered representations, by B₃. Cauchy–Schwarz in each convolution coefficient and summation give (1) for arbitrary phases and weights and without any independence hypotheses. At modulus m=M its constant is at most 18M.

By duality, for every coefficient vector (c_ξ) on ℤ/M and every A⊂[0,M) as above,

    ∑_{a∈A} |∑_ξ c_ξ e(ξa/M)|² ≤ (18M)^(1/3) (∑_ξ |c_ξ|^(6/5))^(5/3). (2)

In particular, given K≥1 distinct frequencies and arbitrary phases at those frequencies, the number of points a∈A where their normalized mean has modulus at least δ is at most

    (18M/K)^(1/3) δ^(−2).                                               (3)

The exponent of K in (3) is sharp uniformly in A,M and the selected frequencies, even at δ=0.99. For any prime p>3 form

    A_p={t+(3p)(t² mod p)+(3p)²(t³ mod p): 0≤t<p}.

This is B₃. Equality of sums of three such integers yields equality of each of the three base-(3p) digit sums since none can carry. Reduction modulo p gives equality of the first three power sums of the t's in the field. Newton's identities, using invertibility of 2 and 3, give equality of the elementary symmetric polynomials. The two monic cubics consequently have the same root multiset, including multiplicities. The least digit recovers t. The set has p elements and lies below 13p³. Put M=1300 K p³ and use frequencies 1,…,K. Every individual character then has real part at least cos(2π/100)>0.99 on every point of A_p. Thus all p=(M/(1300K))^(1/3) elements are exceptional. In particular a uniform exponential saving in K would fail in the arbitrary-frequency setting.

## Continuous restriction for every tangent

Let μ be any vague limit along T→∞ of T^(−1/3)∑_{a∈A}δ_{a/T}. For f∈L²(μ) of compact support write E f(ξ)=∫f(x)e(ξx)dμ(x). Then

    ||E f||_{L⁶(ℝ)} ≤ 6^(1/6) ||f||_{L²(μ)}.                           (4)

First take continuous compactly supported f. The corresponding discrete E_T f has period T. Orthogonality over a full period gives its sixth-power integral as T times the sum of the squared unnormalized triple coefficients times T^(−2). Each exact integer sum has at most six ordered representations, hence this integral is at most 6(∫|f|²dμ_T)³. For an arbitrary fixed bounded frequency interval, take T large enough that a full period contains that interval. Pointwise convergence of E_T f and Fatou now bound its limiting integral by 6(∫|f|²dμ)³. Exhaust the real line. Density in L² of a fixed compact neighborhood, and L¹ convergence there, extend this to the stated f. Density gives also the bounded extension operator on all of L²(μ).

Take R<∞ and η>0. A uniformly η-separated real-frequency family Λ has the sampled estimate

    (∑_{λ∈Λ} |E f(λ)|⁶)^(1/6) ≤ C_(R,η) ||f||₂                         (5)

whenever f is supported in [0,R]. Choose a Schwartz function ψ whose Fourier transform equals one on [−R,R]. Then E f=ψ*E f, by Fubini on the finite compactly supported measure fμ. Hölder gives |E f(t)|⁶≤||ψ||₁⁵(|ψ|*|E f|⁶)(t). Separation gives sup_s∑_{λ∈Λ}|ψ(λ−s)|<∞ by rapid decay, uniformly over all such families. Integrate (4) to obtain (5). Its dual, for character sums on [0,R] against μ, has the ℓ^(6/5) norm on the coefficient sequence as in (2).

This forces every compact restriction of μ, and every finite measure absolutely continuous with respect to it, to be Rajchman (its Fourier transform tends to zero at infinity). For the compact restriction itself, a sequence of frequencies tending to infinity at which the transform stays bounded away from zero would have a separated subsequence, contradicting (5). The same reasoning works for L² densities and then for L¹ by approximation. Exhaustion by compact sets handles any finite measure absolutely continuous to μ.

## Metric discrepancy for arbitrary separated sequences

Fix any prescribed sequence (λ_n) of mutually η-separated real numbers, in any order. For μ-almost every x the fractional parts {λ_n x} are uniformly distributed modulo one, with star discrepancy, for every ε>0,

    D_N*(x) = O_(x,ε,R,η)(N^(−1/6) (1+log N)^(3/2+ε)).                (6)

The conclusion holds simultaneously for any given countable family of sequences, with the null set allowed to depend on that family. It includes all integer bases at once and any prescribed sparse subsequences, and holds for each individual tangent independent of stationarity.

To prove (6), work first on [0,R]. For each integer h≥1 the frequencies hλ_n remain η-separated, with the same constant in (5). Duality gives

    ||∑_{n∈I} e(h λ_n x)||_{L²(μ|[0,R])} ≤ C_(R,η) |I|^(5/6)

for any finite index set I. For N=2^k, decompose every prefix of {1,…,N} into at most one aligned dyadic interval at each length. At level r, pointwise maximum of the character sums is bounded in L² by the square root of the sum of their L² norms squared. Thus

    ||max_{j≤N}|∑_{n≤j} e(h λ_n x)||₂
       ≤ C_(R,η) N^(1/2) ∑_{r=0}^k 2^(r/3) ≤ C'_(R,η) N^(5/6).

The triangle inequality gives the bound C' (1+log N) N^(5/6) for the L² norm of the sum of these prefix maxima weighted by 1/h over 1≤h≤N. By Chebyshev, the measure of points where this weighted bound exceeds C' N^(5/6)(1+log N)^(3/2+ε) is summable over N=2^k. Borel–Cantelli and the Erdős–Turán discrepancy inequality at H=N yield (6) for every prefix length j∈(N/2,N]. Countable exhaustion in R and ε gives the assertion. For sequences of distinct integers one may obtain (5) directly from finite orthogonality and periodicization; the real-frequency version permits genuinely nonintegral sequences.

In particular a prescribed exceptional set for equidistribution of dilates of an arbitrary separated sequence has zero mass for every tangent arising from an integer B₃ set. This tests candidate tangent supports within the remaining singular cases; absolute continuity of the tangent itself is unnecessary.
