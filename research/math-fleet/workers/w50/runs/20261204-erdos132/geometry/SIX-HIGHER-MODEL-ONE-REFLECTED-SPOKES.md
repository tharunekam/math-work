# An off-axis, off-circle observer forces an algebraic step in model 1

Rotate the six pins 1,u,u²,u³,u²v,u/v into p,p⁻¹,p³,p⁻³,q,q⁻¹, with p²=u and q=pv. Keep eight distinct chord squares. For any additional off-axis observer measuring only those squares, let S₁,δ₁ be the sum and signed difference of its squared spokes to p,p⁻¹; define S₃,δ₃ and S_q,δ_q analogously. All differences are nonzero. Write H=2−u−u⁻¹ and A=S₁−S₃. In the mirror coordinates δ₁=−4y sin θ and A=−4H x cos θ, with p=exp(iθ). The identity sin 3θ=(3−H)sin θ gives δ₃=(3−H)δ₁. Substitution into S₁/2=1+x²+y²−2x cos θ gives

    A²+H(4−H)δ₁²+2H(4−H)A+H²(4−H)(4−2S₁)=0.

The unit circle is given by H(S₁−4)−A=0. The excluded H=0,4 would repeat a pin. For q=exp(iφ) the sine and cosine projection differences give

    (u−1)δ_q=(uv−v⁻¹)δ₁,
    (u²+u⁻¹−u−1)(S₁−S_q)=(uv+v⁻¹−u−1)A.

The original chart uses the reciprocals of u and v. The verifier makes that substitution in the monomial order.

Reflection permits normalizing the order of the first distinct hue pair. This gives 1568 four-spoke assignments. Each determines a unique site, since A and δ₁ give its Cartesian coordinates. Just one normalized assignment satisfies the first difference equation identically. It represents the two additional pins q,q⁻¹. Of the others, 154 have an impossible nonzero constant after removal of the old-value discriminant components. Another 1402 have coprime specializations of the first two relations over the split finite field. The specialization retains both extreme coefficients in the second torus coordinate, so an actual common positive-degree factor over Q(u) would survive. The eleven remaining records are completed by checking every ordered pair of distinct labels for the final spokes. Seven records have no possibilities at a degree-preserving finite-field specialization. Each of the other four leaves one label pair. For each final record, the full characteristic-zero common factor over Q(u)[v] divides a power of H(S₁−4)−A: exact polynomial gcds show equality of the relevant degrees. The generic identity record was also replayed through the last gcd join; all 14 of its modular survivors are on the unit circle. The saturation divides only the explicitly listed zero and equal old squared chord components, by exact polynomial division.

An actual extra observer beyond the mirror axis and unit circle must therefore have algebraic u. This single-observer assertion holds independently of rarity. In a hypothetical n≥17 one-rare board, the seven-concyclic and five-collinear closures leave at least seven sites outside the six host pins and the symmetry axis. Since each normalized record can account for at most two mirror positions, at least four distinct records must occur for the same algebraic u. A bound on all such isolated boards needs an additional finite check.

Run `node six-higher-model-one-reflected-spokes.js`. The formula implementations and every surviving exact-gcd degree are backed by `six-higher-model-one-reflected-spokes.json`.
