# Conditional angular laws with arbitrary marked circle characters

Let A_n be integer Sidon rows and X_n(θ)=Σ_(a∈A_n) w_(n,a)e(aθ), θ uniform on the circle, with Σ|w|²=1 and δ_n=max|w|→0. In the same angular sample mark any countable list of moving characters ζ_n=(e(k_(n,1)θ),e(k_(n,2)θ),…). For every joint weak limit (X,ζ), the conditional law of X given ζ is nonatomic almost surely. In particular for every measurable complex predictor g, P(X=g(ζ))=0. All integer mark frequencies can depend on the row. The assertion concerns one measurable function of the limiting marks. Each separate finite row is of course already determined by its underlying angle.

## Conditional covariance

For two infinitesimal coefficient vectors u,v on A_n with bounded ℓ² norms, let Z_u=Σu_a e(aθ). For any integer d,

    |E[Z_u conjugate(Z_v)e(dθ)]−1_(d=0)〈u,v〉|≤||u||_∞ ||v||_∞.

For d≠0 a unique directed pair can have difference d; for d=0 this is Parseval. Apply the identity to every finite character monomial in ζ_n, whose frequency is a single integer d_n. Its expectation is 1_(d_n=0). Bounded angular fourth moments give uniform integrability of all products. Thus for any finite orthonormal row of coefficient vectors with maximal coefficient tending to zero, any joint limit of (Z_1,…,Z_m,ζ) satisfies

    E[Z_i conjugate(Z_j) | ζ]=1_(i=j).

Trigonometric cylinder monomials determine measures on the countable compact torus. The same argument with one site and with an unsigned pair gives conditional mean zero and conditional unconjugated covariance zero. One can replace i,j by general convergent deterministic Gram entries. The limiting law of the mark tuple is Haar on a compact subgroup: each finite-row law is Haar on a compact subgroup and convolution-idempotence passes to the weak limit. Equivalently every cylinder character of its limiting law has expectation zero or one, and the characters of expectation one determine the subgroup. A deterministic limit β of attainable angle-shift mark tuples preserves this Haar law, since the shifted finite-row distributions are unchanged.

## Excluding any measurable predictor

Suppose E={X=g(ζ)} has probability p>0. Fix an integer m>24/p. Choose δ>0 with P(0<|X−g(ζ)|≤δ)<p/(8m). Under Haar measure on the compact mark subgroup, translation of a finite measurable g is continuous in probability. This follows by approximating a truncation of g by a continuous function in L¹ and using its uniform continuity. Hence some neighborhood of the identity guarantees P(|g(βζ)−g(ζ)|>δ/2)<p/(8m) uniformly for β in it. It suffices to control a fixed finite list of L marked coordinates.

Apply the augmented local frame construction of [SingleRankSidonSmallBalls.md](SingleRankSidonSmallBalls.md) to v_n(t)=(w_a e(at))_a and to the L unweighted mark coordinates e(k_(n,l)t). Choose one fixed radius r small enough that shifts of augmented radius mr keep those L coordinates in the above neighborhood (including its closure by shrinking it), and that 4m²r²/δ²<p/(8m). The weighted frame proof applies since eventually max |w|²≤1/(2m). Its Gram lower bound λ_m(r)>0 is independent of n, although it can be small. We obtain m shifts t_(n,i), each of augmented radius ≤mr. Extract a further subsequence for their Gram matrices, for their countable marked multipliers β_i, and for the joint complex shifted variables X_i and X,ζ. Every (X_i,β_iζ) has the same law as (X,ζ). The lower-semicontinuous L² bound E|X_i−X|²≤m²r² passes to the limit.

On E, the event X_i≠g(β_iζ) is contained in the union of (i) the nonzero residual annulus with outer radius δ, (ii) |X_i−X|>δ/2, and (iii) |g(β_iζ)−g(ζ)|>δ/2. Each has probability <p/(8m). Therefore with probability ≥5p/8 all m shifted equalities hold. This use of equality in the limiting probability space avoids requiring any rate of approximation of g by functions of the finite marks.

Whiten the m-vector of shifted polynomials using their deterministic Gram inverse square roots. The matrices converge along the extracted subsequence and have operator norms at most λ_m(r)^(-1/2). The resulting vectors have orthonormal coefficients and maximal coefficient tending to zero. Write their limit vector as Z. On the simultaneous equality event Z=b(ζ), where b is the whitened vector of the g(β_iζ). For S=Σ_i |Z_i|² the exact Sidon fourth pairings at finite n give E[(S_n−m)²]≤m, hence E[(S−m)²]≤m by lower semicontinuity. In particular P(S≤m/2)≤4/m. On the event ||b(ζ)||²>m/2, conditional covariance gives E[|〈Z,b/||b||〉|² | ζ]=1, choosing any unit vector when b=0. Thus P(Z=b, ||b||²>m/2)≤2/m, by conditional Markov. It follows that P(Z=b)≤6/m<5p/8, a contradiction.

A regular conditional distribution on C with atoms of mass ≥ε on a set of positive mark probability admits a measurable choice of one such atom there (equivalently use nested rational half-open dyadic squares, selecting the first branch containing such an atom). Applying the preceding statement for each ε=1/j proves the stated conditional atomlessness. In particular every finite list of complex projections of a joint infinitesimal Sidon Fourier field, given the marks, has zero probability of landing on any *specified measurable affine hyperplane* whose normal is fixed and has limiting coefficient norm strictly positive.

## Gaussian moments below the uniqueness order

For integer B_h rows, h≥2, any finite infinitesimal family of Fourier coefficient vectors with bounded ℓ² norms and convergent Gram matrix has, given the same arbitrary countable marks, exactly the proper complex Gaussian mixed moments of degrees ≤2h−1, with that Gram matrix. The conditional law itself need not be Gaussian.

Here is the uniform finite signed-fiber estimate. Fix d positive or negative slots in total, and an integer value for their signed sum. Call a tuple proper when no site in its positive slots occurs in a negative slot. Repetitions on the same side are allowed. If d≤h, every proper signed fiber contains at most h! ordered tuples. Cross-add two presentations of the same value to get two equal d-sums; B_h implies B_d by padding, and cancellation of disjoint opposite supports recovers both multiplicity lists uniquely. If d>h fix any r=d−h coordinates. The remaining h-slot proper subtuple has a prescribed value and at most h! ordered completions. For d≤2h−1, let each slot ν have an arbitrary coefficient vector w_ν with ℓ² norm ≤1 and maximum ≤δ≤1. With r>0, multiply the products over all r-subsets S using equal exponents 1/binom(d,r). Each selected slot is raised to power d/r inside its factor. Hölder gives

    Σ_(proper fiber) ∏_ν |w_ν(a_ν)|
      ≤ ∏_(|S|=r) [h! ∏_(ν∈S) Σ_a |w_ν(a)|^(d/r)]^(1/binom(d,r))
      ≤ h! δ^(d−2r) = h! δ^(2h−d).

For r=0 the estimate is h!δ^d. These bounds hold at every integer value including zero.

In any mixed angular product pair identical sites across opposite signs until its residual tuple is proper. There are boundedly many patterns for fixed degree. Every matched pair contributes an absolute summation cost at most one by Cauchy–Schwarz. Any term leaving a nonempty proper residual costs o(1), uniformly in the marked Fourier frequency, by the estimate above. A fully cancelled tuple contributes only at zero frequency, and is counted by the usual complex Wick pairings. Distinct-site Wick tuples are counted exactly once, while overlaps between different Wick bijections require at least two paired sites to coincide. Their absolute contribution is O_d(δ²), by bounding two of the four coefficients at that site by δ and summing the other two by Cauchy–Schwarz. This proves the asserted finite asymptotic identity with the factor E of the cylinder monomial in the marks. The 2h moment bound follows directly from B_h uniqueness and Hölder, so every lower-degree product is uniformly integrable. Passing to joint weak limits and using cylinder characters identifies the conditional moments.

Degree 2h is different. Fixing h coordinates leaves at most h! completions, but the Hölder bound then gives δ⁰. This reflects the possible nonzero sixth-order angular escape of a cubic B₃ row.
