# Physical half transfers along the fixed-point-free Vega16 involution

Write E(w)=Σ_{uv∈E} w_u w_v over unordered edges of the registered sixteen-vertex graph, and let m(w) denote its least half cost. Throughout, w is any nonnegative normalized real weighting; invariance under an automorphism is unnecessary.

Use the eight ordered pairs numbered 0 through 7:

| i | (v_i,v'_i) |
|---|---|
| 0 | (0,5) |
| 1 | (1,4) |
| 2 | (2,3) |
| 3 | (6,7) |
| 4 | (8,9) |
| 5 | (10,13) |
| 6 | (11,12) |
| 7 | (14,15) |

Swapping both ends of every pair simultaneously is an automorphism. Put p_i=w(v_i), q_i=w(v'_i), t_i=min(p_i,q_i). Write L_i for the indicator of the edge inside pair i. For i<j let a_ij be the indicator of v_i∼v_j and b_ij the indicator of v_i∼v'_j, and put B_ij=a_ij−b_ij. The original graph has five internal pairs L={0,1,4,6,7}, and fourteen nonzero B. The literal table is in Vega16PairedControls.lean.

### Explicit upper bounds for every capacity

For each sign vector ε∈{−1,1}⁸, set h(v_i)=ε_i t_i/2 and h(v'_i)=−ε_i t_i/2. The selectors s±=w/2±h stay in their capacity boxes and have mass one half. Therefore

    m(w) ≤ E(w)/4 − Σ_i L_i t_i²/4 + (1/2)Σ_{i<j} B_ij ε_i ε_j t_i t_j.

Indeed the average cost of s± is E(w)/4+E(h). Contributions inside each pair and between two different pairs give the displayed expression. Keeping the cheaper selector further subtracts

    (1/4) |Σ_i ε_i t_i ((Aw)(v_i)−(Aw)(v'_i))|,

where A is the original 0–1 adjacency matrix. This latter term may be kept when comparing the full sign family. The simultaneous sign reversal exchanges the two selectors.

The least combined-cost bound requires only twelve masks. A mask fixes ε_7=1, and ε_i=1 iff bit i is set for i<7. The twelve masks are 7,39,66,67,70,71,72,73,76,77,88,120. Every other mask has a superset of the frustrated edges B_ij ε_i ε_j=1 of one of those twelve. Their weights t_i t_j are nonnegative. On the uniform weighting, masks 7 and 88 each frustrate just two edges. Direct substitution gives E(s)=4/256, the uniform endpoint minimum in the previously registered full enumeration.

A single closed-form, sign-free consequence is

    m(w) ≤ [E(w) − Σ_{i∈L} t_i² − Σ_{B_ij≠0} t_i t_j]/4.

To obtain it, take masks (7,64,70,73,79,88) with integer multiplicities (2,1,1,1,1,2). At most two of the eight weighted choices frustrate any single signed edge. Hence E[B_ij ε_i ε_j]≤−1/2 on every signed edge. The coefficient −1/2 is optimal for one simultaneous edgewise control distribution: the four edges (2,4),(4,5),(2,6),(5,6) cannot all be satisfied, so any distribution frustrates at least one of these edges with probability at least 1/4. The cheaper-selector term above may also be averaged over these six masks to strengthen the closed-form bound.

In particular, a sufficient condition for the original target m(w)≤1/50 is that the bracket in this bound be at most 2/25. For positive weights with E(w)≤2/25 the result is strictly below 1/50. The bracket supplies an explicit extension into E(w)>2/25.

### A matching bound on any finite graph

For any matching M in a finite graph, start with w/2 and independently send ±min(w_u,w_v)/2 between the endpoints of each matched edge. Every resulting selector stays in the box and has mass one half. An edge whose endpoints belong to different matched pairs contributes zero expected quadratic perturbation by independence, as does an edge with an unmatched endpoint. Each matched edge contributes −min(w_u,w_v)²/4. Averaging gives the general estimate

    m_G(w) ≤ [E_G(w) − max_M Σ_{uv∈M} min(w_u,w_v)²]/4.

Every positive-weight edge makes this estimate strictly stronger than E_G(w)/4. The fourteen signed off-pair terms in the Vega16 formula arise from explicitly correlated orientations.

### Exact seven-dimensional reduction for all original weights

Pair any original selector coordinates by x_i=s(v_i)+s(v'_i) and d_i=s(v_i)−s(v'_i). Fix nonnegative pair totals x satisfying the single equation Σx_i=1/2 and x_i≤p_i+q_i. Each d_i independently ranges over

    max(−x_i, x_i−2q_i) ≤ d_i ≤ min(x_i,2p_i−x_i).

These intervals are nonempty exactly on the stated x-domain. The original unordered energy has the identity

    E(s) = (1/4)Σ_i L_i(x_i²−d_i²)
           + (1/2)Σ_{i<j} [(a_ij+b_ij)x_i x_j + B_ij d_i d_j].

This follows by substituting s(v_i)=(x_i+d_i)/2 and s(v'_i)=(x_i−d_i)/2 separately in the two aligned and the two crossed possible edges. The only square term in d_i has nonpositive coefficient −L_i/4. With every other d_j fixed the objective is concave in d_i. An endpoint of that interval therefore attains a value no larger than its value at any prescribed d_i. Moving through the eight coordinates gives an endpoint minimum for every x. Conversely every such endpoint choice reconstructs feasible selector coordinates.

Thus the exact minimum for arbitrary, asymmetric weights is the minimum of 256 explicit endpoint expressions over the seven-dimensional boxed simplex in x. When p_i=q_i for all pairs, simultaneous sign reversal identifies the two complementary orientations, leaving at most 128. Establishing the global inequality still requires control of the reduced minimum outside the stated sufficient region.
