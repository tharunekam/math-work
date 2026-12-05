# Three-quarters directional occupancy in the registered signed sphere metric

Let P be the signed sphere of rank d−1 with p points, for d≥2. For a fixed generator a, let c_a(d) count elements of rank d with some shortest word starting with a. Then

    c_a(d) ≤ 3 c_a(d−1),       c_a(d)+c_a(d−1)≤p,
    4 c_a(d)≤3p.

At the terminal rank D with f points, define e_a=# {x of rank D : xa has rank D}. Then c_a(D)=f−e_a, hence

    4(f−e_a) ≤ 3p.

This holds individually for every one of the four registered generators and every modulus n≥2. Thus a signed terminal nondecrease requires at least one quarter of the terminal population to take a horizontal positive translation step and at least one quarter to take a horizontal positive rotation step. If e_a≤f/10 for either generator, f≤5p/6. In the three-valent projective graph the corresponding bounds are c_a(d)≤2c_a(d−1) and 3(f−e_a)≤2p for both rotation and translation. The argument uses no expansion or finite-volume threshold.

To prove the first inequality, take a minimal spelling of x beginning with a and drop its last letter. The parent y is in the preceding rank and still has a minimal spelling beginning with a, since d≥2. It has at least one generator leading to its own preceding rank. Each such parent therefore has at most k−1 possible children in a group with a symmetric list of k generators. Distinct elements with the same parent require distinct endpoint neighbors. No uniform choice of a canonical spelling is necessary; the union of the child sets suffices. Repeated matrix generators at a small modulus do not affect this upper bound.

For the second inequality use the finite superlevel U={x : |x|≥d}. The number of elements crossing from rank d to d−1 by left multiplication by a⁻¹ is c_a(d). The number of preceding-rank elements crossing *upwards* by a⁻¹ is the number leaving U under a, equal to the number leaving U under a⁻¹ for any finite set and permutation. Therefore exactly c_a(d) elements of P go upward under the fixed left a⁻¹, while exactly c_a(d−1) go downward under that same map. The two subsets are disjoint. The final c_a(d)≤(k−1)p/k follows by elimination. Inversion and the equality of exit counts for inverse generators identify the count with that for the stated right step a on the terminal rank.

The universal finitary inequalities also give projective-strength estimates with a bounded absolute error on every original signed rank. At each cutoff the signed superlevel differs from the twofold preimage of the projective superlevel by at most four elements. Addition or removal of one point changes the number of exits under a permutation by at most one, since the change depends on its immediate incoming and outgoing neighbor. Also the signed size of any rank differs from twice the corresponding projective rank by at most four, by subtracting two split counts that lie in [0,4]. Consequently for every signed marked generator one has

    3 c_a(d) ≤ 2p+20.

Indeed c_signed≤2c_projective+4≤4p_projective/3+4≤2p_signed/3+20/3. For any sequence of unbounded signed terminal ranks, a nondecrease thus requires horizontally adjacent fractions ≥1/3−o(1) for each of S and T. This is additional to the all-size one-quarter threshold. The more general two-rank bilateral bounds for *different* generator directions remain in bilateral-directional-bound.md.
