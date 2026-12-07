# A specific order for the H1 counterexample

Take n=10^100 and the permutation b in the H1 section of parity-ramp-counterexample.md. The elementary estimates there give

    log[per(sort bands 2,3 of b)/per(b)] > (4(n−2)/n²)(1/15−1/1000)>0.

Thus this particular finite order contradicts H1 without numerical permanent evaluation. The constants below are intentionally loose; the smaller orders suggested by a determinant approximation are not certified by this calculation.

## Uniform input bounds at this one n

Along the whole interpolation, the departure of X=2F/n² from J−DKD has absolute row sums at most 14/n: six exceptional entries from distances 1,2,3 cost ≤12/n, and all other discrepancies cost ≤2/n. The absolute alternating sum of each K row is ≤2/n by splitting at the central extremum. Thus the row sums s of X satisfy |s_i−1|≤20/n. At most n/8+2 band values fall below n/8 along the interpolation; at most n/2+8 columns are bad across any two rows. The row-normalized matrix has common row mass at least 1/16.

On osc(w)≤1 the tilted row overlap is at least 1/(16e)>1/48. Thus the oscillation Lipschitz constant of G in the scaling proof is ≤1−1/96. We have osc G(0)≤21/n, so the ball of radius 3000/n is invariant. At its fixed point |w_i|≤(3000/n+21/n)/2<1600/n and |v_i−1|≤2000/n. This gives max S_ij≤3/n, min off-diagonal S_ij≥1/n², and S row overlap at least 1/32 (rescaling or row normalization changes the reference overlap by a factor tending to 1, bounded below by (1−2000/n)²(1−20/n) here). Use ρ=31/32.

## Effective one-hole remainder

For r≤floor(√n), the Γ recurrence has multiplier ≤63/64 and additive term ≤6r/n. The crude terminal bound is 18 n². At r≤√n/2 its iterated contribution is <1/n using (63/64)^64<1/2 and floor(√n/128)≥1100 with room to spare. Thus

    Γ_r−1 ≤ [6(64r+4032)+1]/n ≤ 25000(r+1)/n.

Set R=10000. For r≤R+1, raising Γ_r to the r-th power gives ≤1+50000r(r+1)/n by exp(u)≤1+2u for 0≤u≤1/2. The sum of independent distinct-column weights on any r rows is ≥1−3r(r−1)/(2n). Normalizing therefore gives |Q−1|≤100000(r+1)²/n.

The entries of T have magnitude ≤2/n. Thus the first/last row norm bound gives |(T^j)_il|≤4ρ^(j−2)/n for j≥2 and |A_il|,|B_il|≤130/n. The constant part of h is bounded by 65/n; summing the zero-mean resolvent in oscillation costs at most (260/n)/(1−ρ), so |h_i|≤8500/n. Directly |L_r−1|≤20000(r+1)²/n and |E_r|≤130000(r+1)²/n. Omitting the disallowed mass from the nonconstant part of the L recursion costs ≤60000(r+2)³/n². Two such recursion errors and the nonzero coefficient sum times min E therefore give

    η_r ≤ (31/32) η_(r+1) + 10^6(r+2)³/n²   (r<R).

Since η_R≤260000(R+1)²/n, and the row mean of E₁ is zero,

    n sup|E₁| ≤ 10^6(R+2)^4/n + 260000(R+1)² 2^(−floor((R−1)/32))
             < 10^(−70).

The interval nη₁ is controlled without assuming the asymptotic o(1/n) estimate.

## Effective derivative gap

The replacement of each v_i v_j by 1 costs at most 4100/n on a single term's multiplier. In the constant cofactor difference the linear terms telescope at their two endpoints, and the two quadratic sums cost ≤8·10^6/n; the whole cost is <9·10^6/n. The two unscaled h terms telescope with error ≤17000/n, and the multiplier error on the two bands costs ≤2·4100·17000/n. The multiplier error on A costs ≤2·4100·130/n. On T, replacing v_i v_j by 1 inside S costs ≤16400/n across the two bands. The finite cardinality corrections to 2[b_t(2)−b_t(3)]/n cost ≤20/n. In total these costs are <2·10^8/n. The two E₁ band sums contribute <3·10^(−70).

The difference T−B₀ has absolute row sums ≤8500/n (rescale X by v_i v_j and add 14/n) and entries ≤3/n in magnitude, so its Hilbert–Schmidt norm is <160/√n. Each T,B₀ has Hilbert–Schmidt norm at most 3 and operator norm at most ρ. The sum over both band-shift tests of the trace-norm telescope for all j≥3 is at most

    (960/√n) Σ_{j≥2} j ρ^(j−2) < 2·10^6/√n.

The row sums of K are ≤4/5. For a fixed shift d=2,3 and a given power j the trace-to-band error is ≤2d(4/5)^(j−1)/n. Both shifts and all odd j≥3 cost ≤50/n. Thus the error in the integrated normalized derivative, after the linear interpolation term cancels, is bounded by

    2·10^8/n + 3·10^(−70) + 2·10^6/√n + 50/n < 1/1000.

The exact top-eigenvalue Rayleigh bound in the main proof supplies 1−16/15=−1/15 on the inverted-minus-sorted side. This proves the asserted strict finite comparison.
