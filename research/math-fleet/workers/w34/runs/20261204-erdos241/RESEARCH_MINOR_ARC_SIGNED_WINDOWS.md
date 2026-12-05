# Signed phase densities in spatial windows and a strict Fourier bound

Worker w34, 2026-12-05 UTC. This written interval result strengthens the minor-frequency conclusions of RESEARCH_MINOR_ARC_CYCLIC_TRANSFER.md. It restricts the limiting phase distributions of genuine near-maximal B3 sets. It does not bound the unknown cubic density supremum by one.

Let A_j⊆[1,N_j] be B3 sets with N_j→∞, m_j=|A_j|, and m_j³/N_j→λ>0. Suppose N_j||kθ_j||→∞ for every fixed positive integer k. Write ρ for a weak subsequential limit of the empirical laws of (a/N_j,aθ_j mod 1). All measures on the circle use circumference one, and Haar probability is denoted by du. For a spatial interval J, nonzero integer k, and real s, let ν_J be the subprobability obtained by restricting ρ to first coordinate in J and taking the phase ky+sx mod 1. Its mass is p_J. The first marginal has no atoms: the elementary B3 count in a spatial window of length L gives binomial(n+2,3)≤3L+1 for its n labels. Taking nested windows proves the assertion and allows arbitrary choices of interval endpoints.

## Mixed windows

For three spatial intervals J_i of lengths ℓ_i and their phase measures ν_i at the SAME k,s,

    λ ν₁*ν₂*tildeν₃ ≤ c (ℓ₁+ℓ₂+ℓ₃) du,                                (1)

where tilde reflects the circle, and c=1 if the two positive windows are disjoint (endpoints of limiting zero mass may be removed), c=2 in general. For the finite arrays, n=a+b−c ranges over an integer interval with (ℓ₁+ℓ₂+ℓ₃)N_j+O(1) positions. Off the original label set A_j, its ordered representation count is at most two, because B3 identifies the subtracted label and the unordered positive pair. Disjoint positive windows fix the ordering. The degenerate representations on A_j contribute at most 2m_j² triples in total. Put η_j=kθ_j+s/N_j. On any such window of integers of fixed positive macroscopic length, the phases nη_j equidistribute with counting measure normalized by N_j: the nonconstant n-th harmonic exponential sum is O(1/||nη_j||)=o(N_j) for every fixed nonzero n by the stated hypothesis and the triangle inequality. Trigonometric approximation gives the claim for continuous tests. Comparing the finite triple sums against nonnegative continuous phase tests, and using convergence of their product measures, proves (1). A degenerate spatial window has zero limiting label mass.

Taking J₁=J₂=J₃=J of length ℓ>0 and dividing by p³ if p=p_J>0 gives a circle probability with density bounded by M=6ℓ/(λp³), necessarily M≥1. The largest possible first-harmonic modulus of a probability density bounded by M is M sin(π/M)/π. Rotate its first harmonic to be real and move all available density onto the arc of length 1/M with largest cosine. This elementary rearrangement follows also by subtracting its cosine threshold before integrating the difference of the two densities. For sinc(v)=sin(v)/v this gives the hereditary bound

    |∫_(J×T) e(ky+sx) dρ| ≤ p sinc(πλp³/(6ℓ))^(1/3).                 (2)

Here e(t)=exp(2πit); the modulus of the signed triple's first harmonic is the cube of the one-label modulus. For p=0 the integral is zero.

## The arc maximizer and its forbidden convolution

Now assume λ=Λ=limsup_N f(N,3)³/N. The known lower construction gives Λ≥1. For J=[0,1] let ν=ν_J. Each η_j as above is again minor, so cyclic re-indexing gives ν(I)³≤3|I| on all arcs I. Translate to make the first harmonic real and nonnegative. If R is the distance to the center, its quantile at u∈(0,1) then satisfies R(u)≥u³/6. Thus

    |ν̂(1)| ≤ S := ∫₀¹ cos(πu³/3) du.

Equality forces R(u)=u³/6 almost everywhere by strict monotonicity of cosine on the radius interval. The radial law is absolutely continuous, so the two half-axis restrictions are individually absolutely continuous. For every 0<r<1/6, the centered arc [−r,r] attains the greatest permissible mass among all arcs of its length. At each r where the two endpoint densities have Lebesgue values, the derivative of the mass under a small translation is f(r)−f(−r). It must vanish. Consequently the unique maximizing measure up to rotation has density

    f(x)=6^(−2/3)|x|^(−2/3) on |x|<1/6, and zero elsewhere.

It indeed obeys the arc inequality since the centered arc has maximal mass at each length. Its signed triple convolution is essentially unbounded near zero. For example take disjoint dyadic squares x,y∈[r,2r], with 2|v|≤r≤1/30. Then x+y−v∈[3r/2,9r/2]⊂(0,1/6), and the integral of f(x)f(y)f(x+y−v) on each square is at least an absolute positive constant independent of r,v. The number of these squares grows without bound as |v|→0. By contrast (1) implies ν*ν*tildeν≤6/Λ du≤6du. Both the arc envelope and the latter domination are closed under weak convergence (enlarge arcs slightly for their endpoints). Compactness already implies that the supremum under both constraints is strictly less than S.

## An explicit absolute separation

In fact |ν̂(1)| < S−2^(−117). This small explicit gap supplies a reproducible separation without compactness or numerical optimization. Write δ=S−|ν̂(1)|. With the same centering set

    c_n=∫₀¹ cos(πn u³/3) du.

The real n-th harmonic of ν is E cos(2πn R). The Chebyshev polynomial T_n(cos v)=cos(nv) has Lipschitz constant at most n² on [−1,1] (use |sin(nv)|≤n|sin v| and endpoint continuity). The quantile comparison giving δ therefore implies Re ν̂(n)≥c_n−n²δ for every n≥1.

Put C₀=Γ(1/3) cos(π/6)(3/π)^(1/3)/3. For n≥1,

    c_n ≥ C₀ n^(−1/3) − 2/(π n),             C₀>0.62.

Indeed substitute v=πn u³/3 and extend the integral of v^(−2/3)cos v to infinity. Its value is Γ(1/3)cos(π/6), by inserting exp(−εv), applying the gamma Laplace integral, and letting ε decrease to zero. Integration by parts bounds the tail from x by 2x^(−2/3). The constant estimate follows from Γ(1/3)≥∫₀¹ v^(−2/3)(1−v)dv=9/4 and π<22/7.

Take L=2^48 and assume δ≤2^(−117). For n≤L we have n²δ≤n^(−1/3)/32. All real harmonics up to L are then nonnegative: use c₁≥1/2 directly, and for n≥2 use the preceding lower bound with (2/π) n^(−2/3)≤0.64·2^(−2/3). For n≥64 and n≤L this gives the simpler Re ν̂(n)≥(1/2)n^(−1/3).

The Fejér kernel with coefficients (1−|n|/L)_+ is nonnegative and has integral one. Since the signed triple density is at most 6, its integral against this kernel is ≤6. Yet the real term of its n-th coefficient is |ν̂(n)|² Re ν̂(n)≥(Re ν̂(n))³ for these nonnegative real parts. Keeping n=0 and both signs for 64≤n≤L/4 gives a lower bound

    1 + (3/16) Σ_(64≤n≤L/4) 1/n
      > 1 + (3/16) log((L/4)/64)
      = 1 + (3/16)·40 log 2 > 6.

This contradiction proves the explicit separation. It applies also to any sheared nonzero harmonic ky+sx of a limiting globally maximizing spatial/phase profile. A spatial profile paired with an independent Haar phase obeys the constraints without a Fourier obstruction. These estimates on biased phases do not establish that every sufficiently dense integer B3 array must have one.