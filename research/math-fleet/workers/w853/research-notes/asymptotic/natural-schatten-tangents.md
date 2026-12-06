# Natural supporting hyperplanes for the positive even traces

At the natural diagonal scaling let S₀ be stochastic, X=J−S₀ positive semidefinite, a_i=n u_i(0), and J_ij=1/n. Let T_ij=a_i a_j f(|i−j|)/n², E=T−S₀, V=diag(1+y_i), S=VTV, B=J−S, and s≥Σy_i². All quantities below concern the unchanged path matrix and the genuine relabelling f.

The map H↦tr H^{2t}=‖H‖_{2t}^{2t} is convex on real symmetric matrices, by the triangle inequality for the Schatten norm and scalar convexity. Its directional derivative follows by cyclicity of trace. Thus, with p=2t−1,

    tr B^{2t} ≥ tr X^{p+1} + (p+1)tr X^p(B−X).

Put H_i,d=Σ_{|i−j|=d} a_i a_j (X^p)_ij and h_d=−Σ_i H_i,d. The original support in the raw kernel is −〈X^p,E〉=Σ P_d(h_d−h_{d+1})/n², where P_d=Σ_{h≤d}(f(h)−h)≥0 and Σ P_d=n²q/2. By the same Abel identity, the vector of row sums of X^p∘E has Euclidean norm ≤(q/2)max_d‖H_d−H_{d+1}‖₂.

The row sums of X^p∘S₀ are precisely −(X^{p+1})_ii, since X annihilates constants. Expanding VTV−S₀=E+diag(y)T+Tdiag(y)+diag(y)Tdiag(y) gives a natural scale contribution 2Σ y_i (X^{p+1})_ii. If −Σ y_i≤s₋q and d bounds the population standard deviation of n(X^{p+1})_ii, that contribution is ≥−2[(tr X^{p+1})s₋q/n+d√(s/n)]. The linear raw scale error is at most q√s max_d‖H_d−H_{d+1}‖₂ in absolute value. For the last term use ‖X^p∘T‖op≤r_max max_ij|n(X^p)_ij|/n by summing absolute rows. The checker uses the resulting lower support in each positive paired coefficient alongside the previous spectral bounds.

All odd natural matrix powers through thirteen are recomputed by integer matrix multiplication. Each scaled proposed entry has an outward interval from the calibrated 1.000001 natural-scale ratio. With storage denominator U=10^13 let P be the fixed-point approximation to X^p, and ε its largest certified entry error in integer units. If ρ/U bounds the true absolute column sum of X, M/U the maximum absolute row sum of P/U, and ε₁/U the entry error in X̂, multiplication by X̂ with one final integer truncation costs at most ceil((ερ+Mε₁)/U)+1 new units. This is the triangle inequality applied separately to (X^p−P/U)X and (P/U)(X−X̂). Every trace, diagonal deviation, lag difference, gradient length and pointwise matrix maximum follows by outward interval arithmetic. The computed calibration covers 61–66.