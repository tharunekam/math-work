# Fixed rank-ratio span tests for every cubic-price-two row

Under the hypotheses of [WeightedRankIncrementCost.md](WeightedRankIncrementCost.md), fix 0<t₀<1 and 0<c<1−t₀³. Sample only r, with normalized dr/r on any moving rank interval of diverging log width. Then

    limsup P[a_floor(r)−a_floor(t₀r) ≤ c D r³]
      ≤ (sqrt(6D)−I)/K(t₀,c),

where I is the same integral as in the companion theorem and

    K(t₀,c) = ∫_(t₀)^((1−c)^(1/3)) W(t) b(c/(1−t³)) dt,
    b(z) = z^(−1/2)−1+(z−1)/2.

In particular every ordinary B₃ row with a_i≤2i³ obeys the following uniform upper logarithmic frequency bounds. They apply also to changing finite rows whose cap persists throughout the sampled window and its earlier relevant ranks.

| Starting rank | Maximum tested displacement up to rank r | Upper frequency of this event |
| --- | --- | --- |
| floor(r/2) | r³/10 | less than 1/3 |
| floor(3r/4) | r³/50 | less than 0.234 |
| floor(9r/10) | r³/500 | less than 0.155 |

The last displacement is exactly twice the cube of one tenth of r. Thus at more than 84.5% of logarithmically sampled ranks the final tenth has span exceeding its own coefficient-two cube. This is compatible with a global coefficient-two cap; it is a quantitative local test on an arbitrary candidate.

For the proof include G₀=(a_floor(r)−a_floor(t₀r))/r³ as another bounded coordinate in the moving limiting law used in the companion theorem. The rank ratio t is sampled independently of (r,G₀). For t≥t₀ the order of the sequence gives G(r,t)≤G₀. On G₀≤cD and t≤(1−c)^(1/3), the nonnegative convex remainder therefore dominates b(c/(1−t³)). Outside this event use nonnegativity. The integrated convex-remainder budget in (4) of the companion proof is at most sqrt(6D)−I; independence gives the displayed bound after division. Applying weak upper semicontinuity to the closed threshold event gives the limit superior in the original rows. The proof avoids any needed regularity of P(r) at the single moving rank t₀r.

For verification use x=tan(arcsin(sqrt t)/2). The transformed integrand for I is decreasing on [0,1]. Above the threshold t₀ the product with b(c/(1−t³)) remains decreasing until 1−t³=c, after which set it to zero. The [integer audit](verify_fixed_increment_cost.js) rounds down 16,384 right-endpoint rectangles, dropping the one that crosses t₀. Every radical lower bound is obtained using integer square roots; the [receipt](receipts/fixed-increment-cost.json) contains the exact rational lower denominators. These tests do not assert that a positive-lower-density cubic B₃ sequence exists.
