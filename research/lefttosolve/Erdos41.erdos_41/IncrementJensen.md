# Fixed-scale cubic increments from the two-class Jensen bound

Use the setting, weights W(t), integral I and moving-log inequality of [WeightedRankIncrementCost.md](WeightedRankIncrementCost.md). Let 0<t₀<1, 0<c<1−t₀³. If the upper logarithmic frequency of the event a_floor(r)−a_floor(t₀r)≤cDr³ is at least p∈(0,1), then

    sqrt(6D)−I ≥ ∫_(t₀)^((1−c)^(1/3)) W(t) F_p(c/(1−t³)) dt,

where

    F_p(z)=p/sqrt(z)+(1−p)^(3/2)/sqrt(1−p z)−1,  0<z≤1.

This inequality holds along every moving interval of diverging logarithmic width, and for varying finite B₃ rows whose cap applies up to the largest sampled rank. In particular the following events have the stated strict upper frequency on every row with a_i≤2i³.

| Starting rank | Maximum displacement up to rank r | Upper frequency |
| --- | --- | --- |
| floor(r/2) | r³/10 | 0.315 |
| floor(3r/4) | r³/50 | 0.229 |
| floor(9r/10) | r³/500 | 0.154 |

**Proof.** Take a subsequential joint law realizing the frequency limit and include the fixed-ratio normalized displacement as in [FixedRankIncrementCost.md](FixedRankIncrementCost.md). Its closed bad event has probability at least p and is independent of the sampled t. Trim it to mass exactly p with an independent uniform coordinate. For t in the integration range, Z=(a_floor(r)−a_floor(tr))/(D(1−t³)r³) satisfies Z≤z=c/(1−t³) on this event and has total conditional mean at most one. If x denotes its mean on the selected event, then the other class has mean at most (1−px)/(1−p). Convexity and monotonicity of u↦1/sqrt(u) give conditional cost at least 1+F_p(x). For 0<x≤1 this lower bound decreases with x: its derivative equals p/2 times [( (1−p)/(1−px) )^(3/2)−x^(−3/2)], which is nonpositive. The zero-mean case gives infinite cost. On all remaining t Jensen gives cost at least one. Integration against W proves the result by the same difference-energy budget. This is sharp for the conditional two-class mean information.

**Simultaneous tests.** Fix any six positive numbers s₁,…,s₆. At a lower logarithmic frequency strictly above 0.076, each of the six final-tenth increments ending at s_j r exceeds (s_j r)³/500, simultaneously. Translation of log rank by the fixed log s_j preserves each limiting upper frequency, and the measure of a union is at most the sum of the six measures. In particular s_j=(9/10)^(j−1) gives six adjacent real-rank intervals with all six local displacement coefficients above two. For changing finite rows the cap must hold as far as the largest rank tested. The assertion concerns six prescribed tests and imposes no independence on the row.

**Numerical evidence.** The [integer verifier](verify_increment_jensen.js) lowers the transformed I integrand and each F_p summand by integer square roots on 2,048 equal intervals. The functions decrease from the first included interval to their stopping point. For F_p this follows from the derivative above and the monotonicity of c/(1−t³). The [receipt](receipts/increment-jensen.json) gives a strict integer margin for every comparison with sqrt(12). The calculation certifies only scalar comparisons entering the written proof.
