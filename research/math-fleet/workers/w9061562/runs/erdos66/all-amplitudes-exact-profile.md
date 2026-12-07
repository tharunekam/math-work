# An exact fractional formulation for the entire registered H2 hypothesis

For each c>0 define g_c(n)=Σ_{j=0}^n c/(c+j). Its first increment (relative to g_c(−1)=0) is one; later increments are positive and decreasing. Its unique nonnegative antitone fractional convolution square root w^(c) exists by the generic kernel-checked construction. The registered Erdős 66 hypothesis H2 is equivalent to the following assertion:

    For some c>0 and some set A⊂ℕ₀, all prefix sums of e=1_A−w^(c) are bounded,
    and (e*e)(n)=o(log n) through all positive integers n→∞.

Thus one can impose an *exact*, known fractional ordered count at every integer while retaining the full freedom to choose the logarithmic coefficient. The theorem concerns the equivalence of two existence assertions; their truth remains open.

## Matching every amplitude

Integral comparison gives g_c(n)=c log n+O_c(1). Positivity and monotonicity of w^(c) imply that w_n>0 for every n: a zero coefficient would make w eventually zero and g_c eventually zero. For s↓0 put G(s)=Σg_c(n)e^(−sn) and W(s)=Σw_n e^(−sn). Then G(s)~c log(1/s)/s. For example, multiply by s and write log(n+1)=log(1/s)+log(s(n+1)); the latter contributes O(1) to the scaled sum. Uniformity follows by integral comparison on (0,1) with |log x| and on [1,∞) with (1+x)e^(−x/2). Boundedness of w ensures absolute convergence, so W(s)^2=G(s) and W(s)~√c s^(−1/2)√log(1/s).

Karamata's Tauberian theorem for a Laplace–Stieltjes transform of a positive measure, applied to the point masses w_n at n, gives

    Σ_{j≤N} w_j ~ (√c/Γ(3/2))√(N log N)=2√(c/π)√(N log N).

Monotone density now yields w_n ~ √(c/π)√(log n/n). Explicitly, squeeze w_n between the forward and backward difference quotients of this last partial sum on intervals of multiplicative length 1+ε, then let ε↓0. Thus w tends to zero, its sum diverges, and w^(c) is asymptotically equivalent to the registered weight p_n=a√((1+log(n+1))/(n+1)) exactly when c=πa². Every positive registered amplitude is allowed; early terms with p_i>1 only change finite discrepancy constants.

## The two implications

With bounded prefix discrepancies, mixed convolution of the rounding error with its own nonnegative antitone weight is O(1) by finite summation by parts. For w^(c), the reference self-convolution is exactly g_c(n). For p, its self-convolution is asymptotic to πa² log n. This latter constant follows by scaling the central indices to the integral ∫_0^1 [x(1−x)]^(−1/2)dx=π; the omitted end fractions have O(√δ) relative mass at cutoff δ, as in the registered H1. Consequently for either weight the sublogarithmic quadratic-error condition with bounded prefixes is equivalent to the ordered count of its set satisfying r_A(n)~c log n.

Now apply the [two-sided profile transfer](fractional-rounding-transfer.md) since w^(c) and p are asymptotically equivalent and nonincreasing. It produces a new set with the required prefix bound for the other weight and preserves all r(n) to o(log n). The finite-witness formulation in the registered Lean statement is equivalent by the prefix-closed tree argument there. Taking the existential quantifier over c>0, equivalently a>0, proves the displayed assertion.

[Registered Lean H2 and H1](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos66.erdos_66.R1.lean) · [Generic exact fractional theorem](formal/registered/FractionalRootConstruction.lean). The Tauberian input is the standard Karamata Laplace–Stieltjes theorem (Bingham, Goldie and Teugels, Regular Variation, Theorem 1.7.1).
