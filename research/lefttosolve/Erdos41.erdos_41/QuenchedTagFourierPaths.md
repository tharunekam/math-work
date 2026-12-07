# A quenched Gaussian channel for randomly tagged B₃ paths

Let A=(a_i) be any strictly increasing sequence of nonnegative integers. Fix K≥1, R=3K+1, and independent identically distributed integer tags T_i with law p on {0,…,K}. Put b_i=R a_i+T_i, φ(θ)=Σ_t p_t exp(2πitθ), and F_{C,n}(θ)=Σ_{i≤n}exp(2πi c_iθ). All θ integrals below are uniform on R/Z. For brevity write X_n(θ)=F_{A,n}(θ)/√n and Y_n(θ)=F_{B,n}(θ)/√n; path versions linearly interpolate the first ⌊tn⌋ terms with the same √n denominator.

For almost every ONE realization of all tags, and all bounded smooth scalar tests f with bounded derivatives through order three,

∫ f(Y_n(θ))dθ − ∫ E_G f(φ(θ)X_n(Rθ)+√(1−|φ(θ)|²)G)dθ → 0,

where G is a standard centered circular complex Gaussian with E|G|²=1. The same weak comparison holds for the entire paths, with a standard circular Brownian motion replacing G, if A is B₃. These statements allow optional multiplication by an independent uniform global phase. All resulting B are themselves B₃ when A is: in an equal triple sum the tags lie in [0,3K], so reducing modulo R and then subtracting gives equality of the old triple sums.

## Almost-sure comparison for a single tagging of the row

Condition on θ. Subtracting φ(θ)X_n(Rθ) leaves a sum of independent centered complex variables e(Ra_iθ)(e(T_iθ)−φ(θ))/√n, where e(x)=exp(2πix). Its complex variance is 1−|φ(θ)|². Its complex pseudovariance has modulus at most C|F_{A,n}(2Rθ)|/n. Taylor replacement of the summands, one at a time by centered independent Gaussian vectors with the same real covariances, costs O_f(n^(−1/2)); third absolute moments are uniformly bounded before normalization. Gaussian interpolation of covariances costs at most a constant times the sup norm of the Hessian times the sum of entrywise covariance differences. This follows by differentiating the Gaussian expectation along a linear interpolation of the two covariances, adding a small independent Gaussian at both endpoints and then passing to the limit if either covariance is degenerate. Integrated over θ, the pseudovariance error is O_f(n^(−1/2)) by orthogonality. All these bounds are uniform in the deterministic old means, because the relevant derivatives of f are globally bounded.

For the two-frequency product f(Y_n(θ)) f(Y_n(ψ)), use the same replacement in four real dimensions. The covariance and pseudocovariance between the two centered sums have moduli at most C|F_{A,n}(R(θ−ψ))|/n and C|F_{A,n}(R(θ+ψ))|/n respectively, since the tag-only factor is independent of i. Their joint θ,ψ averages are O(n^(−1/2)). Removing the cross terms gives independent Gaussian noises at the two frequencies. Subtracting the squared averaged expectation shows that the variance over the tags of ∫f(Y_n) is O_f(n^(−1/2)). Chebyshev and Borel–Cantelli give agreement with the averaged deterministic formula along n=j³. For j³≤m≤(j+1)³ the L²(θ) difference of the rank-normalized sums is O(√((m−j³)/j³)); this uses only distinctness of b_i and also holds for a_i. The deterministic Gaussian comparison interpolates by the same Lipschitz bound. This proves convergence at every rank. A countable convergence-determining family of tests and tightness give the ordinary weak comparison independently of f on one full-probability event.

For a finite collection of path times, the identical proof applies in fixed dimension. Shared initial segments contribute exactly their lengths divided by n times the scalar complex variance, while their pseudocovariances contribute O(n^(−1/2)) after averaging over angles. Fixed-coordinate interpolation on n=j³ uses orthogonality of the extra summands in each rank prefix. If A is B₃, both tagged and old path laws are tight: the sixth moment of the difference between any two grid-time prefixes is at most six times the cube of their time increment. The same sixth-order estimate up to an absolute constant holds for the linearly interpolated path by treating time increments shorter than 1/n and the two edge segments separately. The comparison processes are tight as well because their scalar random multipliers have modulus≤1 and both old and Brownian paths are tight. A countable family of rational times, joint tightness, and uniqueness of path laws from finite-dimensional distributions show that the bounded-Lipschitz distance between the two path laws tends to zero.

## Brownian approximation over varying cubic coefficients

For uniform digits p_t=1/(K+1), every B₃ row almost surely gives another B₃ row whose normalized path laws obey

limsup_n d_BL(Law(Y_n(path)),Law(W)) ≤ C/√(K+1),

with an absolute constant C and W standard circular Brownian motion. This follows from an explicit coupling in the comparison formula. For each x, the average over the R preimages θ of x of |φ(θ)|² is Σp_t²=1/(K+1), because its Fourier modes have absolute degree at most K<R. Thus ∫|φ(θ)|² sup_t |X_n(t,Rθ)|²dθ ≤ C/(K+1) by the all-prefix sixth maximal bound of [MaximalFourierPhaseDimension.md](MaximalFourierPhaseDimension.md). The expected supremum distance between √(1−|φ(θ)|²)W and W is O(1/(K+1)) since 1−√(1−x)≤x on [0,1]. These two estimates give the displayed bound.

In particular, if one example exists with a_i≤D i³, Brownian path law belongs to the closure of the all-late normalized path laws from genuinely cubic-bounded B₃ sequences when the allowed coefficient ranges over all finite values. The constructed sequence has b_i≤(RD+K)i³. This conditional approximation coexists with the quantitative separation at each fixed coefficient proved by the bounded Gaussian feedback test. It answers a limitation of using any fixed Brownian neighborhood uniformly over all coefficients.

## Exact transfer of escaping sixth moments

Assume A is B₃. Along a subsequence for which the joint laws of (θ,X_n(θ)) converge to a probability law (Θ,X), call e_A=6−E|X|⁶ the escaped sixth moment. This difference is nonnegative because the exact sixth moments tend to six. For a further subsequence as needed to track the finite covering of θ, sample a uniform Rth preimage θ of Θ conditionally on (Θ,X). This construction is exact even before taking limits: pulling back θ↦Rθ uniformly chooses all branches, and symmetric continuous tests over the preimages are continuous functions of Θ. Put Z=φ(θ)X+√(1−|φ(θ)|²)G. Almost surely in the tags, the ordinary tagged scalar laws on this subsequence tend to Law(Z).

Write κ=Σ_s (p*p*p)(s)². Then the escaped tagged sixth moment satisfies e_B=κ e_A. One way to verify the identity is to take the exact expectation over the independent Gaussian G. For m∈C, v≥0,
E|m+√v G|⁶=|m|⁶+9v|m|⁴+18v²|m|²+6v³.
The phase-fiber average of |φ|^(2j) is a constant κ_j=∫|φ|^(2j), j=0,1,2,3, because all these polynomials have Fourier degree≤3K<R. In particular κ₃=κ. Therefore the same formula holds after replacing |X|², |X|⁴ and |X|⁶ by their unweighted moments with the appropriate coefficients averaged over the fiber. E|X|²=1 and E|X|⁴=2 by exact Sidon counting and uniform integrability from the bounded sixth moment. If the sixth moment of X were six, the polynomial would give six since the corresponding Gaussian mixture is again standard Gaussian. Decreasing it by e_A decreases the output by exactly κ₃ e_A. This establishes the formula on each subsequence, with no assumption about where the input mass escaped in frequency.

There is a strictly positive loss in attempting to suppress this scalar escape by repeat tag dilation. Always Rκ≥8/7. For R=4,K=1, writing p=(u,1−u), the sum over the four frequency modes is minimized at u=1/2 and equals 5/4 there, since |φ(k/4)|²=1−2u(1−u)(1−cos(πk/2)). For R≥7 use the FOUR distinct modes ±1 and ±3 on Z/R. Center the tag phases at their mid-arc so the individual angles lie in [−π/3,π/3] and put t=E cos(angle)≥1/2. Thus |φ(1/R)|≥t. The convex polynomial 4x³−3x on [1/2,1] lies below its chord 4x−3, so |φ(3/R)|≥(3−4t)_+. Hölder applied to 3≤4t+(3−4t)_+ gives

Rκ ≥ 1+2[t⁶+(3−4t)_+⁶] ≥ 1+2·3⁶/(1+4^(6/5))⁵ > 8/7.

Here Rκ is the sum of |φ(k/R)|⁶ over k=0,…,R−1 by discrete Parseval and injectivity of the three-digit sum range into these residues. The rational checks 4^6<(132/25)^5 and 14·3^6·25^5>157^5 prove the last strict inequality. These conclusions concern independent bounded-digit tagging; the exact weak comparison is an analytic result, not a Lean proof of Erdős 41.

[Exact scalar kernel](TaggedSixthMoment.lean) · [Finite arithmetic verifier](verify_tag_escape.js) · [Finite arithmetic output](receipts/quenched-tag-scalar.json).
