# One periodic interval for finite lists of arbitrary real scales and arbitrary null sequences

Let x_n be any positive real sequence tending to zero. Fix a finite family of nonzero real dilations S and a desired fraction ε>0. There is an integer frequency λ>0 and a single interval in each period of length 1/λ, occupying less than ε of that period, such that the holes meet every translate of t{x_n} for every t in some open neighborhood of S. The same holes serve the whole list. The points used for different phases and different dilations may have different source indices.

Here is a constructive proof that also specifies where control of the scale interval is lost. Pick k with 1/k<ε and a phase tolerance δ>0 so that 1/k+4δ<ε. For each s in S prescribe k separate phase demands: the values λ s x_n modulo one, at individually chosen indices, should approximate 0,1/k,...,(k−1)/k within δ. List all finitely many demands in any order. For a negative s reflect its target on the circle and replace s by |s|.

For demand j choose an index n_j greater than all previous indices. Set c_j=|s_j|x_{n_j}. Because x_n tends to zero, the choices can ensure c_1<δ and

    c_{j+1} < δ c_j/(1+δ).

For a target phase θ_j the permitted frequency intervals are [(h+θ_j)/c_j,(h+θ_j+δ)/c_j], h any integer. Every interval of length at least (1+δ)/c_j contains one such complete interval: choose the first admissible left endpoint at or above the left endpoint of the given interval. The initial displacement is <1/c_j and the strip width is δ/c_j.

Start with a strip for the last, slowest demand, chosen beyond any prescribed positive lower bound. Working backwards, at each stage the current interval contains a complete strip for the preceding, faster demand by the inequality on consecutive c's. In the innermost strip, of length δ/c_1>1, choose any integer λ. All demands now hold. There are arbitrarily large such positive integers, with samples fixed once the demands and δ have been specified.

For each s the resulting finite sample is δ-close, point by point, to the full k-point grid on the circle. If t is close enough to s that λ |t−s| max_j x_{n_j}<δ, it is 2δ-close at t. Its maximum circular gap is at most 1/k+4δ. The inverse image under y↦λy modulo one of one closed arc of that length meets every translated sample. On [0,1] the fraction of space removed is exactly the arc length, because λ is an integer.

If the original infinite pattern has a finite accumulation point, translate it and if necessary reflect a convergent subsequence to obtain such a positive null pattern. Reversing the affine normalization changes the slopes by a fixed nonzero factor and changes only the free translation for each slope. If the pattern is unbounded a bounded positive-measure witness already excludes every nonzero affine copy.

One consequence is an explicit route for any prescribed countable list of nonzero real slopes. Assign a summable sequence of budgets, block each prescribed slope and its open neighborhood, and subtract the periodic holes from [0,1]. Compact inner regularity gives a compact avoiding witness of measure arbitrarily close to one. The conclusion holds on an open set containing the entire list, which can in particular be dense. This argument does not supply a cover of all nonzero slopes. The radius δ/(λ max x_{n_j}) can shrink with the finite list; dense open scale coverage permits a nonempty closed exceptional set.

This proof removes the rational commensurability and binary-coordinate assumptions of the explicit construction in PrescribedScales.md. That special construction supplies an exact auditable numerical certificate. No historical priority is asserted for the interpolation lemma.
