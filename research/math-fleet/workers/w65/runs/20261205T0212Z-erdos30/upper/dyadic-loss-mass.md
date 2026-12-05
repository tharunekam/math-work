# Weighted lower bound on exact-doubling losses

Write H(m)=h(m²) and L(m)=max(2H(m)−H(2m),0), using ordinary integer subtraction inside the maximum. The square-input Lindström theorem gives H(t)≤t+√t+1 for every t, and the augmented Bose construction gives H(q)≥q+1 for every odd prime q. The following bounds use just these two inputs.

For every positive integer q and J≥1, telescoping the scaled differences gives

    ∑_{j=0}^{J−1} L(2ʲq)/(2ʲq)
      ≥ (2/q)[H(q)−H(2ᴶq)/2ᴶ]
      ≥ (2/q)[H(q)−q−√(q/2ᴶ)−2^(−J)].

Given X≥8, take every odd prime q≤X^(1/3). For each q choose the first J with 2ᴶq>X. Every loss in the displayed sum occurs at an m≤X. Also

    √(q/2ᴶ) < q/√X ≤ X^(−1/6),     2^(−J) < q/X ≤ X^(−2/3).

The chains have disjoint odd parts q. Nonnegativity of L and the prime lower input imply

    ∑_{m≤X} L(m)/m
      ≥ 2(1−X^(−1/6)−X^(−2/3)) ∑_{3≤q≤X^(1/3), q prime} 1/q
      ≥ 2 log log X − O(1).

The last inequality uses Mertens' estimate for reciprocals of primes; changing X to X^(1/3) contributes the constant log(1/3), and both explicit errors times log log X tend to zero. In particular, if the losses are uniformly bounded by C>0, the set of actual strict-doubling failures has reciprocal sum at least (2/C)log log X−O_C(1). Without the uniform bound, this remains an unconditional estimate for weighted loss.

An independent count requires no upper bound on individual losses. For an odd prime q≥3, take the least J with 2ᴶ≥4q. Then √(q/2ᴶ)+2^(−J)<1 and at least one j<J has L(2ʲq)>0. Its argument 2ʲq<4q². Distinct odd primes again give distinct arguments. Thus

    #{m≤X : H(2m)<2H(m)} ≥ π(floor(√X/2))−1 ≫ √X/log X.

These are ordinary mathematical consequences of the two finite-capacity bounds. They quantify the failure of exact doubling. Neither bound contradicts a subpolynomial additive loss, so the main Erdős 30 statement remains open.
