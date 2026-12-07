# The one-eighth neighborhood of a balanced five-cycle

In any finite triangle-free graph, suppose five vertices of a five-cycle each carry at least **7/40** of a normalized nonnegative weighting. The weighting admits a half of unordered edge energy at most **1/50**. Equality occurs precisely for complete balanced blow-ups of the five-cycle on the positive support.

More generally, let c be the uniform measure on the five marked vertices and q any normalized nonnegative weighting on the entire graph. The upper bound holds for (1−t)c+tq throughout

    0 ≤ t ≤ τ = 24/(72+25√19) ≈ 0.1326168534.

The equality characterization holds throughout 0≤t<τ, including t=1/8. Each marked vertex having mass ≥7/40 gives the representation with t=1/8. At the algebraic endpoint this argument gives the upper bound.

## Sharpening the directional quadratic remainder

Use the two physical selectors and the ten label completions of `Uniform-five-cycle-neighborhood.md` at commit 29f0f6d904388c306fc2ea801215e2809296d5e7. We repeat the needed properties. A vertex with two neighbors in the cycle has a unique genuine cyclic label. A vertex with one cycle neighbor has two allowed labels, whose genuine neighbor pairs both contain that vertex. A vertex with no cycle neighbors may receive any label. Write e1,e0 for the two exceptional directional masses, with e=e1+e0. Maximizing 2w_i+w_j over directed cyclic nonedges and allowed labelings gives class masses w and a surplus

    M=2w_i+w_j−3/5 ≥ (2/5)e1+(7/5)e0.

For the retained labeling, all other directed nonedge scores are ≤3/5+M too. If a nonedge pair has combined weight at least 1/2, the original two-class construction is strictly sparse throughout 0<t<6/23, which covers τ. Otherwise the physical directional half v fills class i and class j, and then the residual in the other nonneighbor of i. The corresponding physical half u of c has ordered self-cost 1/25 and mixed cost Q(u,v)≤1/25−M/10.

For every label l, the two nonneighbors j of l satisfy w_j−1/5≤M−2(w_l−1/5). The two remaining labels are the neighbors of l and are nonadjacent to each other. Adding their two directed inequalities bounds the sum of their deviations by 2M/3. The five deviations sum to zero, giving

    w_l ≤ 1/5+8M/9.

Write m=max_l w_l. A one-neighbor exceptional vertex, assigned label l, has only **one** possible additional genuine neighbor class beyond the edges of the completed cycle. The genuine vertices in its assigned class and its alternate class both share its actual cycle neighbor, so they cannot be adjacent to it. These are two of the three labels comprising l and its two nonneighbors. Only the remaining label can contribute an additional good–exceptional edge. Consequently the ordered extra cost between these exceptional vertices and genuine vertices is at most 2m e1. For a zero-neighbor exceptional vertex use the entire selected mass 1/2 in the same estimate, giving at most e0.

Let p denote the selected mass of all exceptional vertices. Their induced subgraph is triangle-free. The weighted edge bound in the preceding proof gives ordered self-cost at most p²/2. The cyclic class cost is 2w_j(1/2−w_i−w_j). Combining these three upper estimates yields

    Q(v,v)−1/25 ≤ 2m e1+e0+p²/2 − (w_j−1/5)²−w_j M.

Since p≤e≤5M/2, the sum of the first three terms is at most

    (2/5+109M/36)e1 + (1+5M/4)e0
       ≤ M(1+545M/72).

For the last inequality compare coefficients with M≥(2/5)e1+(7/5)e0. Completing the square gives

    (w_j−1/5)²+w_j M = (w_j−1/5+M/2)²+M/5−M²/4.

Therefore the original ordered physical self-cost has two simultaneous upper estimates:

    Q(v,v)−1/25 ≤ min(17/200, M(4/5+563M/72)).

The first uses the universal triangle-free bound Q(v,v)≤1/8. For M>0, divide by M. The first resulting function 17/(200M) is decreasing, and the second 4/5+563M/72 is increasing. Their common value is

    B=2/5+5√19/24,

as follows from B²−(4/5)B−(563/72)(17/200)=0. For the physical half s=(1−t)u+tv we obtain

    Q(s,s)−1/25 ≤ Mt (−(1−t)/5+t B).

The upper bound is nonpositive exactly through 1/(1+5B)=τ and is strict for M>0 and 0<t<τ. If M=0 there is no exceptional mass, all five class masses are balanced, and the actual positive support is a subgraph of the balanced cyclic blow-up. The classwise construction and missing-positive-edge argument in the preceding proof give the stated equality characterization. The original five-cycle attains equality at t=0.

The classes used here are defined by neighborhoods on **five individual marked vertices**. The additional-edge estimate uses their actual common neighbors and does not require any hypothesis on unmarked edges apart from triangle-freeness.

## Replay

`node check-five-cycle-eighth.mjs` checks the ten physical price rankings, all eleven neighborhood types, the unique extra permitted genuine class for every one-neighbor assignment, the 8M/9 maximum-class bound, and the exact one-eighth interpolation, including strictness. It uses integer arithmetic on the 515,632 directional profiles in the previous experiment. The real theorem and its algebraic endpoint follow from the inequalities above independently of this finite replay.

A separate thick-core argument, applicable also to arbitrary complete cyclic classes, reaches a larger radius. The calculation here independently controls the first derivative and quadratic remainder when a cycle is marked by five individual vertices.
