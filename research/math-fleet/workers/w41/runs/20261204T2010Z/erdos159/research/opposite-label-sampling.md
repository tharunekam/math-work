# Sampling both labels at a pentagon edge

Work in a finite C₄-free graph of independence number a. Fix uv. Let L be the neighbors of u other than v which are not adjacent to v. Define R symmetrically. Neither side meets the other. Each side induces a matching and isolated vertices, and there are no edges from L to R by four-cycle exclusion. Every true pentagon opposite x has unique labels l(x)∈L and r(x)∈R. Fix any subset U of these opposites and independently retain each left label with probability p and each right label with probability q. A vertex x of U survives when both its labels are retained. Write s=pq.

Take a maximum independent set on the unretained labels. Independently order the surviving vertices uniformly and add every survivor that precedes all its surviving neighbors in U. The result is independent: unretained labels see no surviving opposite, and adjacent survivors cannot both precede one another. If L spans e_L edges, the expected contribution from its unretained labels is (1−p)|L|−(1−p)² e_L. The right-hand contribution is (1−q)|R|−(1−q)² e_R.

For x∈U write d_x for its degree in U. All its neighbors have pairwise different left labels, since two neighbors of x with a shared label would give a four-cycle. The same holds on the right. Let i_x be 1 if a neighbor shares x's left label, and 0 otherwise; define j_x on the right. No neighbor can share both labels with x, by four-cycle exclusion. Conditioned on survival of x, its neighbors still survive independently. One left-sharing neighbor, when present, survives with probability q. A right-sharing neighbor survives with probability p. Each remaining neighbor survives with probability s. With independent uniform priorities in [0,1], condition on the priority t of x. This gives the exact expected contribution of x:

    F_x = s ∫₀¹ (1−qt)^i_x (1−pt)^j_x (1−st)^(d_x−i_x−j_x) dt.

Consequently, for every U, p and q,

    a ≥ (1−p)|L| − (1−p)²e_L + (1−q)|R| − (1−q)²e_R + Σ_x F_x.

If G is also triangle-free, e_L=e_R=0 and i_x=j_x=0. Integration gives the simpler bound

    a ≥ (1−p)|L| + (1−q)|R| + Σ_x [1−(1−s)^(d_x+1)]/(d_x+1).

The summand, as a function of the nonnegative real d, is the integral of z^d on [1−s,1], convex in d. Hence its sum is at least |U|[1−(1−s)^(t+1)]/(t+1), where t is average degree in any nonempty U. For 0<s≤1 with s≤min(|R|/|L|,|L|/|R|), choose p=sqrt(s|R|/|L|) and q=sqrt(s|L|/|R|). When t>0 set s=log(t+1)/(t+1) if it satisfies that constraint. Since (1−s)^(t+1)≤1/(t+1), this implies

    a ≥ |L|+|R|−2sqrt(s|L||R|) + |U| t/(t+1)².

This supplies a simultaneous constraint on the endpoint degrees, the order of the child subset and its average degree. By itself it allows near-quadratic scalar parameter ranges. At p=q=1 the inequality reduces to the random-order local-minima estimate on U.
