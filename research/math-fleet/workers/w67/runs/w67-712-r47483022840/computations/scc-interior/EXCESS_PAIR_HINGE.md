# A positive mixed remainder in the excess-pair bound

Let a=A−t₀ and b=B−t₀ for a positive threshold t₀ below both part masses. Write e_v=(U_v−t₀)_+, r_v=(t₀−U_v)_+, T_A=Σ_Ap_i e_i, E_A=Σ_Ap_i e_i². Then W_A=Σ_Ap_i e_i(B−U_i)=bT_A−E_A. The incoming decomposition gives W_A^0=Σ_{j→i,i∈A,r_j=0}p_i p_j e_i. Define the opposite quantities symmetrically.

For i∈A put x_i=e_i/b and for j∈B put y_j=e_j/a. For two excessive endpoints the arc i→j contributes ab p_i p_j y_j to bW_B^0, and the reverse arc contributes ab p_i p_j x_i to aW_A^0. If either excess vanishes the minimum is zero. Hence aW_A^0+bW_B^0≥ab Σ p_i p_j min(x_i,y_j).

For x,y∈[0,1], put u=x(1−y), v=y(1−x); then uv≤min(u,v). Thus min(x,y)≥xy+x(1−x)y(1−y). Separating both sums gives

    aW_A^0+bW_B^0 ≥ T_A T_B + W_A W_B/(ab).

The factors on the right are the full resources because b²Σ_Ap_i x_i(1−x_i)=W_A. This strengthens the earlier T_A T_B bound whenever both W factors are positive, without stationarity assumptions.

For 0<t<1 let h_t(x)=min{x(1−t),t(1−x)}. Then t(1−t)[min(x,y)−xy]≥h_t(x)h_t(y): for x≤y bound the factors by x(1−t) and t(1−y), and for y≤x interchange them. With H_A(t)=Σ_Ap_i min{(1−t)e_i,t(b−e_i)} and H_B(t) defined symmetrically,

    aW_A^0+bW_B^0 ≥ T_A T_B + H_A(t)H_B(t)/[t(1−t)].

At t=1/2 the additional term is [Σ_Ap_i min(e_i,b−e_i)] [Σ_Bp_j min(e_j,a−e_j)]. Since min(x,1−x)≥x(1−x), this implies the W_A W_B bound. The Lean source gives the two scalar inequalities and the finite weighted double-sum corollary; its pinned kernel check remains pending.

Run `node verify_excess_pair_hinge.mjs` to replay 65,856 hinge bounds on 3,136 deterministic weighted graph instances, including 2,335 with both W factors positive.
