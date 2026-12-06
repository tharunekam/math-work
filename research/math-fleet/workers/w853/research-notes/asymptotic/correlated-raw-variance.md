# The Frobenius cross term at the unperturbed scales

Let P=I−J, X=J−S₀ and T=S₀+E, where E_ij=a_i a_j δ_|i−j|/n². As usual S=VTV is stochastic, V=I+Y, Y=diag(y), q=Σδ_d²/n², R=‖E‖_F²/q and z=‖S−S₀‖_F²/q. Let s≥‖y‖², t≥‖Y‖op, v₋I≤V≤v₊I, C≥n max_i (X²)_ii, and let G bound the maximum Euclidean length of the adjacent increments of w_{d,i}=Σ_{|i−j|=d} a_i a_j X_ij. These are existing natural-only finite quantities. Let r=√(Cs/n) and R≤R₊.

Two paired linear terms have a signed first-order bound: |⟨E,YX+XY⟩| = 2|Σ_i y_i Σ_j E_ijX_ij| ≤ q√s G. Indeed the exact prefix sums of δ are nonnegative and sum to n²q/2, so summation by parts bounds the norm of Σδ_d w_d by n²qG/2.

For the upper direction use S−S₀=P[VEV−YX−XY−YXY+yyᵀ/n]P. The projections are contractions. Also ‖YX‖_F≤r, ‖YXY‖_F≤tr and ‖VEV−E‖_F≤(2t+t²)√(Rq). Expansion of the square of the first four terms and use of the paired linear bound give

    [√(zq)−s/n]₊² ≤ v₊⁴Rq + (2+t)²r² + 2q√s G
                         + [4(2t+t²)+2v₊²t]√(Rq)r.

This implies an explicit lower R in each closed z bin. The normal integer assignment code takes the maximum of that lower and the earlier triangle estimate, checks it against the actual maximum R, and prices the constraint together with the capacity and signed natural-cofactor derivative. Each finite G comes from the original outward-interval natural-power program. The value 0.391 for C in the implementation must be certified independently on the declared order domain.

For the reverse direction put r₀=√((1+C)s/n), b=E1 and B₂≥‖b‖². Expand the unprojected expression S−S₀=VEV+YS₀+S₀Y+YS₀Y, retaining ‖VEV‖²_F and dropping the nonnegative square of the scale correction. The linear pairing at the unperturbed raw scale is 2yᵀb/n−⟨E,YX+XY⟩ because S₀=J−X. The rest satisfies the same Cauchy–Schwarz estimates, now with ‖YS₀‖_F≤r₀. It follows that

    ‖S−S₀‖²_F ≥ v₋⁴Rq −4√(sB₂)/n−2q√s G
                       −[4(2t+t²)+2v₊²t]√(Rq)r₀.

Either direction applies to all band permutations at each calibrated order. The conditional matrix inequalities do not assume a particular location or number of moved bands.
