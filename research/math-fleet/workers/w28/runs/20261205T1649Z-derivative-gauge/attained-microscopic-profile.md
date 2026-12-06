# Microscopic one-sided profiles of the full totient law near attained ratios

Let R=∏_p(1−1/p)^{B_p} with independent P(B_p=1)=1/p and Y=−log R. For squarefree m put r_m=φ(m)/m and y_m=−log r_m. Let K be a compact subinterval of (0,∞), 0<α<13/30, and 0≤β with 3β+2α<1. If Q^{−α}≤η→0, then, uniformly for squarefree m≤Q^β and z∈K,

    P(y_m+z/Q ≤ Y < y_m+(z+η)/Q)
       ∼ exp(−γ) η/[φ(m) z (log Q)^2],                            (1)

    P(y_m−(z+η)/Q ≤ Y < y_m−z/Q)
       = o(η/[φ(m) (log Q)^2]).                                   (2)

Here γ is Euler's constant. Formula (1) concerns an interval of width η/Q offset from the attained value by z/Q. In ratio coordinates its endpoints are exactly r_m exp(−(z+η)/Q) and r_m exp(−z/Q). The second formula is its reflected interval in the logarithmic coordinate. The theorem is unconditional for the full Euler law. It determines a microscopic profile as the observation point approaches an attained value, without evaluating an ordinary derivative at a fixed nonattained point.

**The near-one calculation.** Fix a constant A>2(sup K+1) and Q'=⌊Q/A⌋. If Y∈[z/Q,(z+η)/Q], all prime marks through Q' are absent, since their individual jumps log(p/(p−1)) are ≥1/Q'>(z+η)/Q. Their absence probability is (exp(−γ)+o(1))/log Q' by Mertens' product theorem. The independent post-Q' tail Z'=Q'Σ_{p>Q'} B_p log(p/(p−1)) must lie in the interval starting at zQ'/Q and of width ηQ'/Q. Its starting values stay in a compact subinterval of (0,1). Its width exceeds (Q')^{-α'} for sufficiently large Q and any fixed α<α'<13/30. The k=1 local limit in euler-tail-integer-layers.md gives, uniformly,

    P(Y∈[z/Q,(z+η)/Q])
       ∼ exp(−γ) / log Q' · (ηQ'/Q)/[(zQ'/Q) log Q']
       ∼ exp(−γ) η/[z(log Q)^2].                                  (3)

**Ordinary Euler ratios.** Let u=P⁺(m), with u=1 for m=1, and C_m be the event that the marked primes through u are exactly the prime factors of m. For large Q, u≤Q^β<Q'. On C_m the law of Y−y_m is the tail beyond u. In the unshifted interval in (3) all marks through u necessarily vanish. The probabilities of the two prescribed patterns through u differ by the exact factor 1/φ(m), since the selected-prime odds are 1/(p−1). Thus the contribution of C_m to (1) is exactly (3) divided by φ(m). It has zero contribution to (2).

All other patterns in either interval are inside the larger logarithmic window |Y−y_m|≤(sup K+1)/Q. In the paper attained-cusp-algebraic-remainder.md take ε=1−exp(−(sup K+1)/Q) and H=1/ε≍Q. Its two-sided algebraic estimate gives total exceptional probability

    O( sqrt((b/r_m) ε log H / log log H) )
       = O_K( Q^{−(1−β)/2} sqrt(log Q) ),

where b is the reduced denominator of r_m. Indeed b≤m, 1/r_m≪log log(3m) and εu<1 for large Q. This bound divided by the smallest possible proposed main order Q^{−α−β}/(log Q)^2 tends to zero by 3β+2α<1. Equations (1) and (2) follow. For m=1 the opposite-side event is empty.

**Scope for a construction.** For an isolated fixed m, the normalized slope on the favorable side is asymptotic to exp(−γ)Q/[φ(m) z(log Q)^2], which grows. Letting m grow to the regime φ(m) comparable to Q/(log Q)^2 to target a fixed positive slope would violate the present dominance bound. More sharply, even without dominance, if u≤Q' and a prospective fixed centre stayed within C/Q of r_m in log coordinates, the entire raw prefix C_m contributes at least a constant times 1/[φ(m)log Q] to a window of radius O_C(1/Q) about that centre: set all marks through a fixed multiple of Q except those of m to zero and restrict the remaining tail to ≤1/Q, which has probability tending to one by its expectation. Thus the coarser normalized mass would grow like log Q at that tuning. An individual sequence of tuned attained-ratio peaks therefore cannot by itself yield a finite positive derivative.

**Dependencies.** The actual Bernoulli-tail local limit is euler-tail-integer-layers.md, detached math-work blob c2c0dc3fb3b8278760133f0ec46ab78d59b5a577. The algebraic bound is in research/math-fleet/workers/w28/runs/20261205T1649Z-derivative-gauge/attained-cusp-algebraic-remainder.md. The classical near-one no-mark factor is Mertens' product theorem.