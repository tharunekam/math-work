# A Lean proof of the physical-half interpolation step

The theorem `W113.CapacityInterpolation.three_ray_sparse_half` turns the ternary coefficient test into an actual feasible half for a specified finite graph and three capacity rays. It works over any linearly ordered commutative ring satisfying the Lean source's stated order axioms. The site set and edge list may have arbitrary finite sizes. Each rule in a nonempty finite portfolio has a strictly positive weight.

For each rule and each of the three capacity vectors vᵢ, supply a half vector Yᵢ in doubled units. Its entries must lie between zero and 2vᵢ and sum to Sᵢ, the sum of vᵢ. For an edge list E define the symmetric polarization

$$P_E(x,y)=\sum_{ij\in E}(x_i y_j+x_j y_i).$$

For endpoints i and j the single-rule coefficient is $4S_iS_j-25P_E(Y_i,Y_j)$. Weight these coefficients by the portfolio weights and sum them over rules, producing the six entries of a symmetric 3-by-3 matrix. The Lean antecedent applies the previously proved division-free ternary test to these six entries.

For all nonnegative coefficients a,b,c, the conclusion supplies an actual member of the portfolio. Its blended half Y fits the blended capacities v coordinate by coordinate, has total S equal to the sum of v, and satisfies $25 P_E(Y,Y)\leq4S^2$. If S is positive and each edge of the original graph is listed once, Y/(2S) is a half of the normalized capacity v/S, and its unordered edge energy is at most 1/50.

The proof establishes bilinearity of the physical edge sum from its list definition, expands the entire weighted gap as the ternary quadratic form and applies its proved copositivity. A negative gap for every rule would give a negative weighted sum. This last step yields an existential witness in the original finite portfolio, including when the certified gap is zero. The `blend_valid` lemma proves the box and total-mass conditions independently of the energy calculation.

Lean 4.33.1 compiled both modules. The printed axiom report uses propext, Classical.choice and Quot.sound. To repeat it, compile `CapacityQuadratics.lean` first, then run `LEAN_PATH=. lean -o CapacityInterpolation.olean CapacityInterpolation.lean`. The resulting theorem establishes the general interpolation step. The physical graph enumeration and the reconstruction of individual finite coefficient tables remain in the Node verifiers.
