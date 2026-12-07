# A quadratic bound on exceptional moment projections

Let $A\subset[0,T]\cap\mathbb Z$ be a nonempty $n$-site $B_3$ set. For each unordered four-multiset of sites, write $S,Q,C$ for the sums of its first, second and third powers. Let $P_S$ be the finite set of distinct points $(Q,C)$ at a fixed physical sum $S$. Put
$$J_S=|P_S|,\qquad J=\sum_SJ_S,\qquad e=\frac{\sum_SJ_S^2}{J}.$$
For a nonzero real normal $v=(u,w)$ up to scale, write $F_v=\sum_S|\{uQ+wC:(Q,C)\in P_S\}|$. This is the number of four-sums of the marked graph $a\mapsto(a,ua^2+wa^3)$.

For any $m\ge16$ distinct directions, let $H$ be the mean of their $F_v$. Then
$$H\le J/4\quad\Longrightarrow\quad m\le512\,e(H/J)^2.$$
The effective fibre size satisfies $1\le e\le n$. For each $0<\eta\le1/4$, the number of directions with $F_v\le\eta J$ is at most $1+512e\eta^2$. The quadratic dependence on $\eta$ improves the elementary linear tail from counting pairs of joint labels.

## Incidences in the moment planes

For $p$ points and $\ell$ occupied lines in a real plane, the point–line incidence count satisfies
$$I\le4p+\ell+4(p\ell)^{2/3}.$$
For the constants, connect consecutive points along each line. The resulting drawing of a simple graph has $I-\ell$ edges and at most $\binom\ell2$ crossing pairs of edges. Its vertices have no other vertices in edge interiors. The elementary planar inequality $\operatorname{cr}\ge E-3V$ follows by removing an edge at each crossing and using the planar edge bound. If $E\ge4V>0$, retain vertices independently with probability $4V/E$. Surviving crossing pairs have four different endpoints, giving $\operatorname{cr}\ge E^3/(64V^2)$. Hence either $I-\ell\le4p$ or $(I-\ell)^3\le32p^2\ell^2$. This proves the displayed incidence estimate. The classical theorem is due to Szemerédi and Trotter. [Original paper](https://trotter.math.gatech.edu/papers/38.pdf)

In cloud $P_S$ take every occupied line perpendicular to one of the $m$ normals and write $\ell_S$ for the number of such lines. Directions are distinct and each point lies on one line per direction, so $I_S=mJ_S$ and $\sum\ell_S=mH$. Hölder gives
$$\sum_S J_S^{2/3}\ell_S^{2/3}
\le(\sum_S J_S^2)^{1/3}(\sum_S\ell_S)^{2/3}.$$
Summing the incidence estimate now yields
$$mJ\le4J+mH+4(eJ)^{1/3}(mH)^{2/3}.$$
When $m\ge16$ and $H\le J/4$, half of $mJ$ remains on the left. Cubing gives $m\le512e(H/J)^2$.

Two distinct directions recover every joint point from its two projected levels. Consequently
$$\sqrt{F_v F_w}\ \ge\ \sum_S\sqrt{J_S}\ \ge\ J/\sqrt e.$$
The first step uses Cauchy–Schwarz. For the second, apply Jensen to $x\mapsto x^{-1/2}$ with probability weights $J_S/J$ and $x=J_S$. Thus if $\eta<e^{-1/2}$ at most one direction is below $\eta J$. When $\eta\ge e^{-1/2}$ the claimed bound also covers every family of fewer than 16 directions. Together these give the stated tail for all $\eta$.

## Consequences for cubic shifts

Two distinct length-four representations of one physical sum have disjoint support, since cancelling a common site leaves equal triples. Thus $J_S\le n$. The divisor injection bounds the multiplicity of any one joint label by $M=\max(1,\max_{m\le(2T)^3}\tau(m))$. In particular $J\ge\binom{n+3}{4}/M$. On polynomial-diameter families $T\le n^C$ this gives $J\ge n^{4-o(1)}$. [Divisor injection and two-direction estimate](FourSumMomentProjections.md)

In every family of $m\ge32$ distinct directions, at least half the directions therefore satisfy
$$F_v\ \ge\ J\min\{1/4,\sqrt{m/(2048 e)}\}.$$
Indeed a contrary family of at least $m/2$ small directions would violate the mean bound above. For any $0<\theta\le1$, among $m\asymp n^\theta$ different real shifts $t$, at least half have $n^{(7+\theta)/2-o(1)}$ or more distinct sums of the four marked pairs $(a,(a+t)^3)$. At fixed $S$, the shifted cubic has direction $(3t,1)$, since the terms $3t^2S+4t^3$ are constant. In particular linearly many proposed shifts guarantee a positive fraction with $n^{4-o(1)}$ marked sums, uniformly in the physical location and magnitude of those shifts.

## Actual slopes of two finite rows

The prescribed rank-19 optimizer of price $267/289$ has 7,315 joint labels. Across all real projective directions, exactly 942 directions lose a label and each loses exactly one. The 20-term row of price $1111/1125$ has 8,855 joint labels. Exactly 1,191 directions lose one label each and every other direction preserves all 8,855. The effective fibre sizes are $9199/7315$ and $11237/8855$. The program constructs the primitive integral normal of each same-physical-sum pair of different joint labels, then groups intersections on the actual line to avoid counting a three-point coincidence as three lost labels. [Exact Python census](four_moment_direction_census.py) · [Machine receipt](receipts/four-moment-direction-census.json)
