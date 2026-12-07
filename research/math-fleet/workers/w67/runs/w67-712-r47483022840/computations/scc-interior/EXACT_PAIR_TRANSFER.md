# Exact directional curvature for same-part weight transfers

Use the weighted bipartite tournament with positive weights, a fixed missing cover C and P=3Σ p_v(1−U_v)_+²+KM. Write r_v=(1−U_v)_+ and e_v=(U_v−1)_+. Fix same-part vertices i and j. Write L={v:v→j, i→v} and G={v:v→i, j→v}. The rows of L lose outgoing mass when weight is transferred from j to i; the rows of G gain it. Let F be the total weight of third vertices in selected triples containing both i and j. These formulas apply to any fixed missing-triple family, even without a covering hypothesis.

For 0<t≤p_j send t from j to i, retaining the orientations and selected triples on the positive support, and put

    E(t)=Σ_{v∈L}p_v(t−e_v)_+² + Σ_{v∈G}p_v[t²−(t−r_v)_+²].

The exact finite identity is

    P(p+t(e_i−e_j))−P(p)
      = t(∂_i P−∂_j P)+3E(t)−Kt²F.

Here the e_i in the argument is the usual coordinate unit vector. The rows of i and j are linear in their own changed weight, while every affected opposite row has unchanged weight. The losing and gaining scalar residual remainders for x=1−U_v are respectively

    (x+t)_+²−x_+²−2t x_+ = (t−(−x)_+)_+²,
    (x−t)_+²−x_+²+2t x_+ = t²−(t−x_+)_+².

Both follow by separating x<0, 0≤x≤t, x>t and, for the first formula, x≤−t. The selected triples supply the exact mixed term −Kt²F after their linear contribution. At t=p_j the losing vertex is removed, and every square on the remaining vertices retains its cover. The proof allows arbitrary finite part sizes and any K≥0.

At a stationary minimum of P on the fixed positive support, every sufficiently small positive transfer gives Kt²F≤3E(t). At a global fixed-support minimum the inequality holds throughout 0<t<p_j. At t=p_j under the positive-support minimality premise of SAME_PART_MERGING.md, the smaller support has P≥1 and δ=1−P>0. Consequently

    δ+Kp_j² F ≤ 3 E(p_j).

The earlier merger bound upper-bounds every losing strict/wall remainder by p_j² and every gaining strictly active remainder by p_j². The exact formula also caps rows that cross the wall partway, and vanishes for a losing row with e_v≥p_j. In particular, at either end of each ordered pair either (i) a strict opposite row distinguishes the pair or (ii) there is a losing v with e_v<p_j. If the strict opposite signatures of i,j agree, both directed differences contain such a near-wall witness, using the corresponding displaced weight in each direction.

At an interior local minimum divide by t² and let t decrease to zero. Let D_S be the strictly active mass in L∪G, and W_L,W_G the respective masses of wall vertices. The two separate one-sided inequalities imply

    KF ≤ 3(D_S+min(W_L,W_G)).

The earlier SYMMETRIC_WALL_HESSIAN.md already proves the general averaged wall matrix, giving half weight to every wall. SAME_PART_MERGING.md already proves the coarse finite merger and positive-gap half-Gram estimate. The exact finite scalar remainder and the signed wall minimum above retain orientation and actual distances from the wall.

Run `node verify_exact_pair_transfer.mjs`. The independent BigInt score evaluator uses unconstrained small oriented bipartite graphs, arbitrary missing triples and integer thresholds, retaining the gradient difference explicitly. The fixed-seed run checked 20,294 directed transfer identities, including 1,910 directions with residual walls and 4,767 transfers that crossed a strict chamber boundary. The quantitative minimum premises enter only the mathematical consequences.
