# Frequency of the factor-two and factor-three drifts

Let A be any B₃ subset of the natural numbers. Write C(N)=|A∩[1,N]| and F(v)=C(v³)/v. For every P≥1 there exist K,t≥1, uniform over all A, with this property. If v≥1 and C(v³)≥v/P, then at least (v+1)/K integer sites w in [v,2Kv] satisfy

max(|F(2w)−F(w)|, |F(3w)−F(w)|) ≥ 1/t.

In particular, if the exceptional sites for each positive threshold have ordinary asymptotic density zero, then C(N)/N^(1/3) tends to zero through all natural radii. This premise permits arbitrarily many isolated or clustered exceptional sites. A set whose normalized counts fail to converge to zero forces a fixed threshold to be exceeded on a positive fraction of infinitely many multiplicative intervals. If liminf is positive, the same fraction estimate applies on every sufficiently late such interval.

**Uniformity.** The ordinary smooth multiplier argument in TwoDilationCounting.md works along any sequence of sets A_n and base radii v_n. Indeed, the estimate 0≤F_n≤6 is uniform, as are the integer error obstruction at fixed P and the bracketing of any fixed d by ratios of 2,3-smooth numbers. If no common K,t existed, take K=t=n+1 and choose A_n,v_n violating the assertion at every multiple up to K. Both drifts then tend to zero along every sequence m v_n with fixed m. Telescoping first extends this to all smooth multipliers; bracketing then extends it to every fixed d. Because there are finitely many d in the explicit integer obstruction for P, eventually all of their integer counting errors are at most v_n, contradicting density of v_n.

**Counting.** For a set X of dense bases in [a,b], choose for each v∈X a witness m≤K. The map v↦(m,mv) is injective because m is positive. Thus |X|≤K times the number of active sites in [a,Kb]. A single dense v implies that all w∈[v,2v] are dense at the weaker parameter 2P, using C(w³)≥C(v³). This gives the displayed interval bound. Dividing the count of the larger initial interval [1,2Kv] by its length gives a lower proportion of at least 1/(2K²) at each dense base.

No unconditional control of either drift is assumed or proved for the full conjecture. The files TwoDilationRecurrence.lean, TwoDilationFrequency.lean and TwoDilationStatistical.lean contain the corresponding theorem sources; pinned kernel verification is pending.
