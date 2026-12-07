# A sharp blind strip for the adaptive capped-prime criterion

Write L=log H, h=log L and u=log h, with H tending to infinity through the dyads. For every ε>0 and all sufficiently large H, **every** squarefree m satisfying

    H ≤ m ≤ H exp((1−ε)Lu/h)

fails the capped-score criterion of adaptive-divisor-truncated-prime-height.md, for every choice λ≥1. Thus allowing a separate cap for each candidate would still leave this entire strip. The constant 1 is sharp for the combinatorial criterion without a constraint on the Euler ratio or on the centre.

For a divisor b|m, b≤2H, write s=m/b and let P(b) denote the dyadic insertion penalty in that result. The actual log cost is

    C(b,λ)=log P(b)+log Z(λ)+Σ_{p|s} log⁺(p/λ),
    Z(λ)=∏_{p≤2H}(1+min(1,λ/p)).

Passing the criterion requires log(m/H)≥C(b,λ). Suppose some b has C≤(1−ε)Lu/h. The penalty is at least max(1,b²/H), for the dyadic band defining it, hence log b≤L/2+o(L). From m≥H it follows that log s≥L/2−o(L).

Set λ₀=2Lu/h². If λ≥λ₀, monotonicity and the primes λ₀²<p≤2H give

    log Z(λ) ≥ (1−o(1))λ₀ Σ_{λ₀²<p≤2H} 1/p
             = (2+o(1))Lu/h.

Here the reciprocal prime sum is h−log h+O(1), by Mertens' theorem, and λ₀/p=o(1) uniformly. Thus λ<λ₀. Fix any δ in (0,ε); the primes p≤L/h^δ contribute o(L) to log s by the Chebyshev theta bound and squarefreeness. For larger p the ratio log⁺(p/λ)/log p is at least its value at p=L/h^δ and λ=λ₀, which is ((2−δ)u−log(2u))/(h−δu). Consequently

    Σ_{p|s} log⁺(p/λ) ≥ (1−δ/2−o(1))Lu/h.

This contradicts the assumed cost.

For sharpness, fix η>0. Choose an odd prime b in [√H/2,√H], so log b=L/2+O(1) and P(b)=1. Choose successive primes from [L,3L], stopping the first time log(bs)≥L+(1+η)Lu/h. The prime number theorem guarantees the supply and the overshoot is O(h). Then log s=(1/2+o(1))L, its prime count is (1/2+o(1))L/h, and every constituent prime has log p=h+O(1). At λ=L/h² the residual cost per such prime is 2u+O(1), and log Z≤λ Σ_{p≤2H}1/p=O(L/h). Hence C(b,λ)≤(1+o(1))Lu/h and this divisor passes. This last construction is an extremal example for the score as a function of integer factorization.

## Independent audit of the positive capped-score theorem

Within each fixed remainder s, the Euler-ratio insertion interval has length Oₓ(1/H), since R_s≥R_m>x. Distinct squarefree insertions have distinct ratios by the largest prime in their symmetric difference. Farey spacing in the b≤√H and 2ⁱ√H bands yields the claimed weighted Oₓ(1) insertion count. On the selected set H/m≤w(s)/(ZP(b)) and log m/log T_m≤O(1+log s/L). The finite product and its exact logarithmic first moment give Oₓ((1+λ)/L²) per dyad from Σ_{p≤2H}(log p)/p=O(L). The stated summability at λ=L/h² and the illustrative fixed numerical margin follow. This proof applies equally at rational and irrational interior centres.
