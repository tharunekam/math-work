# From cumulative word counts to positive mass in fixed integer cells

The finite combinatorial input needed below consists of an order H≥2, the set D of scaled pure denominations, the count B(n) of ordered H-coin words having total at most n, and B(n)/n→λ=H! together with M(X)=O(X^(1/H)). Write α=1/H. This section proves the only analytic lower input in SIGNED_GRID_LOWER.md. One-sided cell lower estimates suffice.

## Finite exponential moments

For a positive integer W and j≥1 let r=exp(−j/W), T=W², and F_W(j)=sum over coins s≤T of r^s. Raising the finite sum to the Hth power gives the sum over all ordered words with every label at most T. All terms are nonnegative. This lies between the weighted sums of all H-words of total at most T and of total at most HT. At either cutoff N the weighted word sum equals

    (1−r) Σ_(0≤n<N) B(n) r^n + B(N) r^N.

This follows by telescoping the increments B(n+1)−B(n), with B(0)=0. For every δ>0 the input asymptotic gives a finite Cδ with |B(n)−λ n|≤Cδ+δ n for all n. Replacing B(n) by λ n in the display changes the sum by at most Cδ+δ Σ_(1≤n≤N) r^n. This is exactly the cutoff-independent estimate in FiniteLaplace.lean. Now (1−r)W→j by the derivative of exp at zero, and r^N≤exp(−jW)→0. Hence Σ_(1≤n≤N) r^n / W→1/j for both cutoffs. The sandwich followed by δ↓0 proves F_W(j)^H/W→λ/j. The factors are nonnegative, so W^(−α) F_W(j)→(λ/j)^α.

## A polynomial test for one cell

Use the positive measure on t>0 of density t^(α−1) exp(−t); its total is Γ(α). For a polynomial P define the real functional

    I(P) = λ^α / Γ(α) · ∫_(t>0) t^(α−1) exp(−t) P(exp(−t)) dt.

The integral of the kth monomial is λ^α(k+1)^(−α) by the Gamma integral. With the finite sum

    L_W(P) = W^(−α) Σ_(s∈D,s≤W²) exp(−s/W) P(exp(−s/W)),

the moment limit above therefore gives L_W(P)→I(P), term by term in the finite polynomial. Absolute integrability follows by bounding P on [0,1] and using Gamma integrability. This step requires no measure-valued convergence.

Fix an integer a≥1. On z∈[0,1], choose a continuous bump f supported inside [exp(−a−1),exp(−a)], between zero and one, and equal to one when exp(−a−3/4)≤z≤exp(−a−1/4). A trapezoid with linear sides suffices. Its integral against the functional is bounded below by

    λ^α / (2 Γ(α)) · exp(−a−1)(a+1)^(α−1),

using the interval [a+1/4,a+3/4] for t. Choose a polynomial Q uniformly within δ of f on [0,1], and set P=Q−δ. Then f−2δ≤P≤f on the whole interval. Choose δ>0 small enough that subtracting 2δ I(1) costs at most half the displayed lower bound. Since I(1)=λ^α and I(P)>0, for sufficiently large W we have L_W(P) at least a quarter of that lower bound. On the other hand, the pointwise inequality implies

    L_W(P) ≤ exp(−a) W^(−α) · |D∩(aW,(a+1)W]|.

At either endpoint the bump vanishes, so the endpoint convention is harmless. Multiplying back gives

    |D∩(aW,(a+1)W]| ≥ [λ^α/(8e Γ(α))] W^α (a+1)^(α−1).

The positive constant is independent of a. The threshold in W and the approximating polynomial may depend on a. Only finitely many a are needed after the Ramsey threshold or finite number of surviving cube labels has been fixed.

## Verified declarations in the pinned Mathlib source

The checked pin is 0df444a360eaa60ab8c11dca51a86af692955474. Source presence is a weaker check than Lean elaboration of a new application.

| Step | Declarations and exact file | Local work still required |
| --- | --- | --- |
| Expand the finite Hth power | `Finset.sum_pow'`, line 165 of [Algebra/BigOperators/Ring/Finset.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/BigOperators/Ring/Finset.lean#L165), blob cdd6f7f559520a37ac4bb25734ca70c2a8bddf8c. Its output is the function tuple in `Fintype.piFinset`. | Equate the product of weights to the weight at the sum; reorganize the positive finite sum bounds using the precise word count B. |
| Abel estimate | `weightedPrefix_eq_count_increments` and `weightedPrefix_error` in FiniteLaplace.lean, current project-local source. | Identify increments of B with actual words of that exact total. Prove the normalized cutoff limit. |
| Finite geometric sum | `geom_sum_mul_neg`, line 240 of [Algebra/Ring/GeomSum.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Ring/GeomSum.lean#L240), blob 14c675fd023d5e0e62b207d531a33c339efb1129. | Apply at the moving r and T, and normalize by W. |
| Small exponential slope | `Real.hasDerivAt_exp`, line 267 of [ExpDeriv.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/ExpDeriv.lean#L267), and `HasDerivAt.tendsto_slope_zero_left`, line 93 of [Deriv/Slope.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Calculus/Deriv/Slope.lean#L93). | Compose the slope with −j/W; positive W avoids 0. |
| Reference moment integral, integrability, positive normalization | `Real.integral_rpow_mul_exp_neg_mul_Ioi`, `Real.GammaIntegral_convergent`, `Real.Gamma_pos_of_pos`, lines 465, 66, 443 of [Gamma/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Gamma/Basic.lean#L465), blob 8aea69baf716966861315823d437f041abc7b9a4. | Finite polynomial expansion and integral linearity; compare the bump on its half-unit central interval. |
| Real polynomial approximation by evaluations | `exists_polynomial_near_of_continuousOn`, line 109 of [Weierstrass.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/ContinuousMap/Weierstrass.lean#L109), blob 5684143b2ef6ddb183ce44c74b53ea933c28e9cb. | Instantiate the trapezoid, subtract a constant, and compare the resulting finite sums and integral. |

The complete pinned public module index [Mathlib.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib.lean) (blob e5c0e22680d50c6bd8826b0b6bbb57e300473551) contains no module name with Karamata, Tauberian, RegularlyVary or WienerIkehara. This is an index check, not an exhaustive claim about theorem names. The finite exponential-moment proof avoids depending on any such declaration. The previous continuous strip proof remains an independent paper verification.
