# Uniform strict bounds near 5,812,060 original ray pairs

Let G be the physical twelve-site graph with mask 24542 in the sixteen-site Vega graph. Normalize all capacities to total mass one. Take any of the strictly certified pairs in original region 7, 85 or 87 of the [two-generator theorem](All-two-generator-cones.md). Let x be any mixture of its two normalized rays with both coefficients between one third and two thirds. Extend x by zero to the full sixteen sites. For another normalized capacity w, let ρ = ½∑|wᵢ−xᵢ|. Then the minimum edge mass of a physical half at w satisfies

$$M(w)\leq \frac{1}{50}-\frac{L}{200}+\frac{\rho}{2}.$$

| Original region of the pair | Strict pairs | Exact uniform L | Strictness radius in total variation |
|---|---:|---:|---:|
| 7 | 1,558,429 | 4/29,123 | 1/728,075 |
| 85 | 1,309,735 | 7/133,232 | 7/13,323,200 |
| 87 | 2,943,896 | 7/133,232 | 7/13,323,200 |

Thus every capacity at distance strictly less than the indicated radius has a half of edge mass strictly below 1/50. These neighborhoods permit positive capacity on all four additional physical sites. The same statement holds in any finite simple graph containing the original twelve sites as an induced subgraph.

**Exact slack.** For primitive rays of masses S and T, the physical half assignments of the segment theorem have diagonal slacks d,e and mixed slack g, in the notation of that theorem. At parameter t their normalized slack is

$$F(t)=d(1-t)^2/S^2+2gt(1-t)/(ST)+et^2/T^2.$$

Dividing F by 200 gives the gap of that explicit half from 1/50. Put P=dT², Q=gST, R=eS² and D=S²T². It suffices to check the endpoints of [1/3,2/3] and the stationary point inside this interval if P−2Q+R>0. The endpoint values are (4P+4Q+R)/(9D) and (P+4Q+4R)/(9D). The stationary value is (de−g²)/(P−2Q+R). The verifier checks the location by integer multiplication and compares reduced fractions exactly. Taking the smallest value over every strict pair gives the table. These are minima for the particular certified halves.

**Perturbing a physical half.** Clip a half h at x coordinatewise to the new capacity w. The lost mass is at most ∑(xᵢ−wᵢ)₊=ρ. Redistribute this lost mass in the spare capacity until obtaining a half h′ at w. The total increase over those coordinates where h′ exceeds h is at most ρ. Along the segment from h to h′, all neighborhood masses lie between 0 and 1/2. A neighborhood mass is exactly the partial derivative of the unordered edge mass with respect to its own coordinate. Integrating these derivatives gives E(h′)−E(h)≤ρ/2. The same argument with x and w exchanged gives |M(w)−M(x)|≤ρ/2 on the entire capacity simplex.

Run `python3 replay-neighborhoods.py`. It regenerates the source-bound capacities and the original physical half witnesses, recomputes every central minimum, and reports a generator pair attaining each tabulated value.
