# Energy-weighted true marks and compatible conditional increment maps

The nearly perfect all-origin eight-law gives two unconditional conclusions. The genuine original marks become almost single-valued under a physical reweighting. Modes of blocks of one through seven genuine increments add coherently on the same conditional physical collision experiment, with defect at most three times the original relative error. All the underlying physical weights retain positive definiteness in each transverse sidelength.

Fix an actual marked row with cap-one marginal m(x), mean α>0, normalized balanced-eight mass C and marked-arrangement defect at most ηC. Write b_ℓ(t,v) for the marked ℓ-fold convolution of signed independent pairs at physical displacement t and output v. Its physical marginal is r_ℓ(t)=Σ_v b_ℓ(t,v)=(m*ṽm)^{*ℓ}(t), with normalized convolution in the physical variable and counting in the output variable. Thus C=E_t r_ℓ(t)r_{8−ℓ}(−t)=E(m^{*8})²≥α^16.

For 1≤ℓ≤7 choose ψ_ℓ(t) to maximize b_ℓ(t,v). Conditional on total physical displacement zero and on the displacement t of the chosen block, its output and the output of its complement are independent. Their cancellation probability is bounded by the largest atom of the first law. Consequently

  E_t [r_ℓ(t)−b_ℓ(t,ψ_ℓ(t))] r_{8−ℓ}(−t) ≤ η C.

Now take disjoint children of lengths i,j with i+j≤7. Under that *same experiment*, each child's empirical output misses its mode with probability at most η, and the parent's empirical output misses its own mode with probability at most η. The actual empirical outputs add. Therefore

  E_{u,v} r_i(u) r_j(v) r_{8−i−j}(−u−v)
    1[ψ_i(u)+ψ_j(v)≠ψ_{i+j}(u+v)] ≤ 3η C.

Every displayed physical weight integrates to C. The analogous error bound for any prescribed tree of subblocks follows by adding the individual node error bounds. This avoids an inverse-density penalty from conditioning independently on the prescribed shifts.

To separate one original positive vertex x from the other fifteen, use its physical collision marginal

  ρ(x)=m(x)(m^{*8}*ṽm^{*7})(x),     Eρ=C,     0≤ρ(x)≤m(x).

Let P_x denote the actual conditional output law over the rectangle origins at x. Conditional on x and the physical balancing relation, its mark is independent of the other fifteen outputs. Those outputs predict it. Thus E_x ρ(x)(1−max_v P_x(v))≤η C. On G={x:max_v P_x(v)≥1−√η}, at least 1−√η of the ρ-mass remains, and its modal value agrees with at least 1−√η of the true marked origins at every retained physical point. The weight ρ has density at least α^16 and is dominated pointwise by the original marginal. All of ρ(x), r_ℓ(t)r_{8−ℓ}(−t), and r_i(u)r_j(v)r_{8−i−j}(−u−v) use only nonnegative products and averages of raw rectangle marginals at physical arguments. Their Fourier coefficients in either transverse sidelength are therefore nonnegative and sum to at most one, by the raw positive-definite expansion. This applies to the unnormalized physical weights before selection of any output modes.

The common-probe theorem at 33191b5 applies to raw ρ and core ρ1_G when √η≤1/(1024M), with M its sampling count. This accuracy is attainable under actual all-origin purification even though α depends on the purification. Write t=1+ceil(log₂(1/β)) for density β before purification. Choose the output relative defect parameter η=2^−2048 t^−20 and use η/4 in the initial Riesz restriction. Its number of rounds is ≤2^77 t, since log₂(16/(β^256 η))≤2^12 t. The selected row bound of be784d2 gives log₂(4/α)≤2^84 t. Since Eρ≥α^16, log₂(4/Eρ)≤2^89 t. The sampling count M is at most 2^385 t^4, so 1024M√η<1. Thus one common tuple can place the true low-rank Bohr generators into spectra of products of the unfiltered tilted marginals on a positive-density set of directions, with its Bohr region inside (G−G)−(G−G). These generators have the transverse joint product property. This does not yet make the deterministic modal map an exact Freiman-six map throughout G or provide a complete trilinear model.

The component lemmas give the conditional comparison inequality and the three-event merge bound. Native compilation and completion of the registered theorem are separate obligations.
