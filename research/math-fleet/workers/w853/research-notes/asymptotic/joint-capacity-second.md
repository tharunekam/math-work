# Joint assignment for the second trace and the capacity

In the natural-adjoint calculation take p=1 and let A_d be its adjusted lag weights. Let β_d=Σ_i a_i a_{i+d}. For each band permutation δ_d=f(d)−d define W=2Σδ_d(β_d+A_d/2)/n². This single linear statistic represents the first-order changes of both the scaling factor and the second trace. The integer assignment dual for W also uses the lower and upper endpoints of the raw-variance interval.

Write H for the normalized stochastic permanent and C for the log capacity gain. Suppose that a bound on the connected expansion gives H≥H₀>0. Its positive leading polynomial is P(v)=Σ_{j≤r/2} c_j d_j, where v=tr(B²) and the other positive trace variables have fixed lower bounds. The coefficients d_j are defined by Σd_j x^j=exp((vx+Σ_{a≥2} t_a x^a/a)/2). The normalization constants c_j are positive. At the lower support v₀ used in H₀, the derivative of the polynomial with respect to v is P′(v₀)=Σ_{j≥1}c_j d_{j−1}/2≥0. All higher derivatives are nonnegative for v≥0. The same absolute adverse and tail bounds used in H₀ apply throughout the variance cell. Consequently for any other valid lower v₁ and 0≤λ≤P′(v₀) one has H≥H₀+λ(v₁−v₀). This also holds when v₁≤v₀, because H≥H₀.

Use the adjoint support at p=1 and write g for its lag-vector increment bound, h for its adjoint vector, u for the even spectral cap, s≥‖y‖² and r for the maximum raw row mass. With D the raw perturbation operator bound, set E₁=q√s g+s[u/n+D max_i X_ii+2r‖h‖∞]. If V₋ bounds ‖B−X‖_F² from below, one may take

    v₁ = tr(X²) + 2Σδ_d A_d/n² − 2E₁ + V₋.

The capacity estimate gives C≥2Σδ_d β_d/n²−B₂/κ, where B₂ bounds the squared raw row-mass error. Take b=min(H₀,2P′(v₀)), λ=b/2. Whenever C≥q/256, e^(C−q/256)H≥H+b(C−q/256). Substitution gives the joint lower

    H₀+b[(tr(X²)+V₋−v₀)/2 −E₁−B₂/κ + W−q/256].

The proof never substitutes unrelated minimizers into W. A conditional dual lower W≥q ξ for every permutation in the cell gives a computable numerical certificate. The integer program first computes both endpoints of A_d by residual-enclosed inversion on the even subspace. It then encloses β_d+A_d/2 before applying nonnegative-prefix summation by parts and the earlier exact dual-feasibility check.
