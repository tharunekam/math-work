# A summable obstruction for the ordered jump gaps of a critical tangent

Let a positive finite measure σ of mass M be supported in a bounded interval, and suppose its s-energy is finite for 0<s<1. Let (J_i) be any disjoint open subintervals of zero σ-mass, ordered by nonincreasing length. Write S_R for the length of the ambient interval left over after deleting the first R holes. If fewer than R holes exist, delete them all. Then

    Σ_(n≥0) 1 / ((2^n)^(1−s) S_(2^n)^s) < ∞.

This bound applies in particular to every positive-mass compact restriction, bounded away from zero, of almost every stationary critical tangent in StationaryTangents.md, with **s=2/3**. In that case

    Σ_(n≥0) (2^(n/2) S_(2^n))^(−2/3) < ∞.

Consequently √R S_R tends to infinity along dyadic R. The stronger conclusion limsup_(R→∞) √R S_R/(log R)^(3/2)=∞ holds as well. In particular, if the holes cover the ambient interval up to a null set, their ordered lengths cannot be O(R^(−3/2)(log R)^(3/2)).

## Energy proof

After removing R holes, at most R+1 closed intervals of total length S_R support the measure. Finite energy excludes atoms, so S_R>0. Set d_R=S_R/R. Splitting the remaining intervals into pieces of length at most d_R gives at most 2R+1 cells: a positive-length component uses at most one plus its length divided by d_R cells, and zero-length isolated points may be discarded. Allocate boundaries consistently. For two independent σ-points, the combined mass of pairs falling in the same cell is at least M²/(2R+1) by Cauchy–Schwarz. Thus the unnormalized correlation C(r)=σ²{|x−y|≤r} satisfies C(d_R)≥M²/(2R+1).

At R=2^n the scales d_R fall by at least two at each step because S_R is nonincreasing. The intervals [d_R,2d_R] have disjoint interiors. The layer-cake identity I_s(σ)=s∫₀^∞ C(r)r^(−s−1)dr and monotonicity now give a lower bound c_s M² Σ_R R^(s−1)S_R^(−s) over these dyadic R. This proves summability. If S_R≤C R^(−1/2)(log R)^(3/2) eventually at s=2/3, the sum dominates the harmonic series. When almost all length lies in holes, an eventual identical upper bound on ordered lengths |J_R|≤C R^(−3/2)(log R)^(3/2) implies this upper bound on their tails, by summing over dyadic blocks.

## Rank quantiles of an actual hypothetical critical row

Suppose 0=a₁<a₂<⋯ has a bounded cubic deadline and is B₃. Along m=2^j consider jointly the value measures μ_m=m^(−1)Σ_i δ_(a_i/m³) and the rank measures ν_m=m^(−3)Σ_i (a_(i+1)−a_i)δ_(i/m). Both are locally bounded. Their scale change to 2m is a fixed dilation in the respective coordinates, so pushing forward a stationary joint orbit law gives a stationary value law under the factor-eight dilation.

For a joint vague limit (μ,ν), let F(t)=ν([0,t]) for t>0. At continuity ranks t, the step quantiles a_(floor(mt)+1)/m³ converge to F(t) by telescoping. The initial endpoint has no limiting atom because a_i≤D i³; the local B₃ diameter lower bound keeps the inverse images of compact value sets in a bounded rank region. Integrating bounded compactly supported continuous functions of these step quantiles gives μ=F_# Lebesgue measure on positive ranks. In particular a restricted rank interval [u,v], 0<u<v, supplies the submeasure σ=F_#(Lebesgue|[u,v]) of mass v−u. Its support is contained in a compact value interval bounded away from zero. For typical stationary pairs the critical energy theorem therefore supplies I_(2/3)(σ)<∞.

Choose u,v at continuity points of F. Each jump at an interior rank t creates an open zero-σ-mass value interval (F(t−),F(t)), of length ν({t}). Their total lengths are at most F(v)−F(u). After removing the R largest of them, the remaining span S_R is therefore subject to the displayed summability bound. If ν restricted to (u,v) is purely atomic, these jumps exhaust the span up to null sets. Its ordered atom weights cannot have eventual bound C R^(−3/2)(log R)^(3/2). If continuous variation remains, it is included in S_R. This last argument concerns usual limits at a fixed tangent; it makes no assertion that one may choose simultaneously diverging R depending on a finite row before taking the tangent limit.

## Sharpness for the energy estimate

For p>3/2 the logarithmic power above can be replaced by p in a measure-theoretic example. Give the two endpoint children of each level-(n−1) interval equal mass and common length

    l_n=2^(−3n/2)((n+n₀)/n₀)^p.

Choose n₀ sufficiently large so that the ratios l_n/l_(n−1) stay below a constant less than 1/2. The central holes then have lengths comparable to l_(n−1) and occur with multiplicity 2^(n−1). The holes at successive levels decrease in length for large n, because their ratio tends to 2^(−3/2). Thus S_(2^n) is comparable to 2^n l_n, or 2^(−n/2)n^p. For two independent fair paths the probability of first diverging at level n is 2^(−n), and their distance is comparable to l_(n−1). Their 2/3-energy is consequently comparable, up to finite initial terms, to Σ_n n^(−2p/3), finite precisely for p>3/2. This establishes sharpness of the logarithmic threshold for the finite-energy implication alone.
