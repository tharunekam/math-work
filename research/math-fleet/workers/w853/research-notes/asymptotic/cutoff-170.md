# Unrestricted path-band permanent comparison at orders 170–199

For every integer 170≤n≤199 and each permutation f of 1 through n−1, extend f by f(0)=0 and define A_ij=f(|i−j|), D_ij=|i−j|. Writing q=n⁻² sum_d(f(d)−d)², the result is

    log(per(A)/per(D)) ≥ q/256.

For the identity the two matrices coincide. Any other permutation has squared displacement at least two and hence q>.000010 on these orders.

The argument uses the signed permanent expansion of cutoff-200.md. Three refinements are proved in raw-abel-scale.md, mixed-bivariate-wick.md, and signed-odd-temple.md. The first sharpens the forcing norm and signed row endpoints in the reflection-even scale interpolation. The second estimates the natural/perturbation cross contraction in the bivariate Taylor comparison. The third bounds the principal eigenvalue of the actual signed, scaled distance kernel through a calibrated odd trial and Temple's inequality. The resulting signed Frobenius and operator bounds apply to the Gaussian tail using covariance |B|.

The directly certified natural input has a_i≤2.543, a_edge≤1.090, natural second trace in [.31087,.31100] and fourth trace in [.06519,.06523]. The full, odd and even Fourier seminorm bounds are .256379717, .135898400 and .122402790. The natural row-square and column increment tests and all four natural entry moments are replayed at each order. The existing signed quadratic omitted-minor proof uses the actual lower natural normalized permanent 1.1692854, rounded down to 1.16, giving K₁≤4.781, K₂≤15.332, and n times the full range divided by two ≤7.173. Its inputs are explicitly passed to the released signed-quadratic module.

Small displacements through .022 are covered by 314 Taylor comparisons. The worst remainder density is .181972303 in the cell with worst slack, where the natural derivative upper is .8269852 and the net logarithmic slack is .2002869. The mixed endpoint capacity gain is at least 1.238175q on [.010,.022]. The signed medium comparison covers [.022,.145] in 144 cells. It gives minimum capacity-adjusted stochastic lower 1.2032904 versus natural upper 1.197541613. The positive paired terms use maximum order 199. All adverse and upper estimates use minimum order 170.

The capacity calculation uses the successive high thresholds .470, .425, .360, .300, .230, .180, .150 and .145, with the universal endpoint estimate beyond .470. Four supplementary intervals supply an exponent of at least 1.225q wherever the medium calculation requests it. The per-row assignment checker treats absolute powers 2 through 8 on its three explicitly checked scale intervals; the signed first-order entry table is recalibrated on 160–199 for use on these 30 orders. All bounds apply to every f, with no enumeration of f.

Run `node cutoff-170.js natural-profile/profile.json` in the asymptotic directory. With the disjoint finite verification through 21 and the prior proof from 200 upwards, the remaining unrestricted orders are 22–169.
