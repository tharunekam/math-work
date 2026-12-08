# Zero loss in expected true cubes under honest empirical indicator rounding

Let G be any finite abelian group, s≥1, and F=1_A−δ1_I where δ=|A|/|I|. Let B coincide with A on I, each exterior point belonging to B with marginal probability δ. The exterior sites may have ANY dependence. Define the actual globally centered indicator f_B=1_B−|B|/|G|. Then
```
E f_B(x)=F(x) for every x,       E C_s(f_B) ≥ C_s(F).
```
The first claim follows since E|B|=δ|G|. For the second, the real true-cube average C_s(f)=‖f‖_{U^s}^{2^s} is convex: ‖·‖_{U^s} is a seminorm and x↦x^{2^s} is convex and monotone on x≥0. Finite Jensen gives the asserted inequality. In particular there is no collision correction and no stochastic empirical-density penalty in the true cube even when s is arbitrarily large. The pointwise values f_B themselves always have absolute value ≤1.

Here is a denominator-free proof of the exact Jensen step using the original box form. Take independent endpoints l_i,r_i∈G and evaluate the physical functions at the sums of their chosen endpoints. For s≥1 this is exactly the joint law of a uniform original cube: conditional on h_i=r_i−l_i, the l_i remain independent uniforms and x=∑l_i is uniform. For real mixed vertex labels f_e let B(f_e) be that mixed multilinear average. Freeze all endpoints except in coordinate i; the inner form is U V, the product of the two face averages. Replacing *both* faces by the first or the second yields U² or V². Thus
```
2 B(f_e) ≤ B(f_(e[i←0])) + B(f_(e[i←1])).
```
Apply this inequality in each coordinate, retaining both child terms, to obtain 2^s B(f_e)≤∑_e C_s(f_e). Expanding C_s(E f_B) with independent color outcomes at the different vertex labels, this inequality averages to C_s(E f_B)≤E C_s(f_B). The genuine one-coordinate box reflection already exists in the worker's BoxSingleDiagonal.box_any_reflections. This derivation only uses finite linearity, independent endpoints and 2UV≤U²+V². It supplies the convexity without an external inverse theorem. Gowers, GAFA 11 (2001), Lemma 3.8, is the corresponding cube inequality.

For independent exterior Bernoulli coloring, the exact R1 AP tests still fail with probability at most 2p⁻³. Since C_s(f_B)≤1, any threshold α with α+2p⁻³<C_s(F) is achieved by one good physical coloring. This directly gives the same literal H2 interface as independent-r1-exact-indicator-rounding.md, with the full cube-side margin enlarged to c−α. It also applies to the original R2 signed indicator reduction at its own parameters.

For a uniformly random exterior set of fixed size T, with q=|G∖I| and t=T−qδ, the barycenter error is EXACTLY
```
E f_B − F = (t/q)1_(G∖I) − t/|G|.
```
If q≥p/2 and T is the nearest integer to qδ, its uniform magnitude is at most 1/(2p): on I the error is −t/p, and off I it is t|I|/(pq). Jensen gives E C_s(f_B)≥C_s(F)−2^s/(2p) by telescoping the bounded factors. If qδ is integral there is zero loss with exact global cardinality. An alternative is to mix sizes floor(qδ) and ceil(qδ) in proportions giving mean qδ. Then E f_B=F exactly with deterministic | |B|−pδ |<1 in every outcome. Sampling without replacement Hoeffding still bounds any future AP sum conditionally on its chosen size, with a deterministic conditional drift at most |Q|/q. Both size classes preserve every genuine prescribed interior color.
