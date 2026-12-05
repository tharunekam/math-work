# Subcritical period growth at actual vacuum jumps

Let a strict vacuum ancestor be a spatially periodic row y that reaches all white after exactly t updates. Its interior white gap g is followed by a black site. Let u≤t be the depth of the latest genuine inverse period jump, let P=2p be the period at that jump and hence at depth t, and let k=t−u. The row at time k along the forward orbit has primitive period 2p and its next image has primitive period p. Here p≥3 for mixed vacuum branches.

1. The width obeys g<P because of the endpoint black and P-periodicity.
2. A spatially periodic row before the halving 2p→p has maximum white gap at most p. Otherwise a block of length p+1 begins at j jointly white with its p-shift. The next two bits of the first row are also white. Output equality at j+1 forces both corresponding bits of the other row white, which would give adjacent agreements in distinct periodic preimages. Such agreements are impossible by left permutivity.
3. A length-g white block contains a length-max(0,g−2k) white block after k updates by the Rule 30 light cone. Thus g≤2(t−u)+P/2.

These local inequalities also apply to a future genuine period drop in an arbitrary Rule 30 orbit, once the present row and the drop row have common period 2p. In JumpGap.lean the lemma gap_before_dyadic_drop has exactly those hypotheses. No distribution of actual inverse branches is assumed.

Suppose the uniform period-growth estimate dP≤cu+K holds at every actual dyadic jump for fixed positive c,d, c<4d and K≥0. The direct bound using only g<P would require c<2d for the same conclusion. Here multiply 2g+4u≤4t+P by c, and use 4dP≤4cu+4K. This yields 2cg+(4d−c)P≤4ct+4K. Since g<P,

    (4d+c)g ≤ 4ct+4K,
    (4d+c)(2t−g) ≥ 2(4d−c)t−4K.

Paths before any dyadic jump have P≤3, absorbed into the additive constant. This reasoning requires no bound on the waiting time between successive jumps. The coefficient 4c/(4d+c) is the optimum of these two elementary inequalities alone. Equivalently, if the supremum of the true jump slopes P/u at sufficiently late jumps is strictly below 4, the minimal left-anchored finite-pulse width grows at least linearly. At the concrete threshold P≤3u+K the bounds are 7g≤12t+4K and 2t≤7(2t−g)+4K. The pure Lean source includes that integer corollary. The same elementary alternatives give a power saving if P≤4u−c₀u^η+O(1) for 0<η≤1: either P≤t and the saving is at least t, or u≥(t−O(1))/4 and the jump supplies 2t−g≥2u−P/2≥c₀u^η/2−O(1).

Under the subcritical-linear hypothesis all intermediate periods are O(t), so a four-state inverse map at an intermediate row of period m reaches its recurrent part in at most three full periods, costing ≤3m spatial sites. Summing over t levels gives O(t²) total retreat. Substitution in the previously proved finite-block estimate a≥t+B_t ⇒ 5n+4t≤5a+2G_t+14 for a singleton center white run n beginning at a then gives a−n ≥ c₁ sqrt(a)−O(1) for some c₁>0. This is conditional. The true subcritical period estimate, any resulting unconditional square-root saving, and the target density 1/2 remain open. The early million-level data give P≤192 there and are finite evidence only.
