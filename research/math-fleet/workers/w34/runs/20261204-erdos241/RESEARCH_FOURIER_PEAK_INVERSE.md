# Inverse theorem for near-unit Fourier peaks of integer B3 sets

Worker w34, Erdős 241. This gives a finite inverse theorem for the original integer labels. Let Λ=limsup_N f(N,3)³/N. A secondary Fourier amplitude tending to its largest possible value has an exact density threshold Λ/2. More generally a peak of reduced denominator q has threshold Λ/q. These identities hold independently of the unknown numerical value of Λ.

## Finite statement

Let A⊆[1,N] be an integer B3 set, m=|A|, m³≥λ₀N with λ₀>0. Write e(x)=exp(2πix), ||x|| for distance to an integer, and F(θ)=m⁻¹Σ_(a∈A)e(aθ). Put

    K=max(2,ceil(32/λ₀)),  J=K(K+3),  B=96J³/λ₀.

If m≥max(16,8J), 0<ε≤1/(12K²), and |F(θ)|≥1−ε, then there are a reduced fraction b/q modulo one, 1≤q<K, and a residue s mod q such that

    N ||θ−b/q|| ≤ B sqrt(ε),
    #{a∈A : a≢s mod q}/m ≤ q²(1+2π²B²) ε.                            (1)

The conclusion extends to ε=0 by passage down through positive tolerances and finiteness of the choices. If θ is specified modulo one, every difference below can be evaluated using consistent local real lifts.

Choose β with e(β) in the direction of F(θ). For independent uniform labels X,Y,Z put T=X+Y−Z. Its centered phase expectation is |F(θ)|³, so E[1−cos(2π(θT−β))]≤3ε. For the nonnegative Fejér kernel

    D_K(x) = (1/K) |Σ_(j=0)^(K−1) e(jx)|²

we have D_K≤K, constant Fourier coefficient 1, and E D_K(θT−β)≥K(1−3K²ε). Indeed 1−cos(ku)≤k²(1−cos u) for integer k, and expanding the K² ordered summands gives the claim.

Each integer t∈[2−N,2N−1] is attained by at most 2 ordered signed triples outside A. On A the excess over that bound is at most 2m−2. Consequently

    E D_K(θT−β) ≤ (2/m³) Σ_(t=2−N)^(2N−1) D_K(θt−β) + 2K/m.

If ||kθ||>K/N for every 1≤k<K, each corresponding geometric sum on this interval has modulus at most 1/(2||kθ||)<N/(2K). The total nonconstant Fejér coefficient mass is K−1, and the interval has at most 3N integers, so the displayed unnormalized sum is at most 4N. This would give E D_K≤8/λ₀+2K/m≤3K/8, whereas the lower bound is at least 3K/4. Some k<K therefore has N||kθ||≤K. Reduce the fraction obtained by rounding kθ to the nearest integer and dividing by k. We obtain b/q as above with η=N||θ−b/q||≤K.

The original labels have E|e(θX)−e(β)|²≤2ε. Since |e(x)−1|≥4||x||, at least 7/8 of them satisfy ||θX−β||≤δ, δ=sqrt(ε). If η>0, put x=X/N and fix a residue of X modulo q. After fixing a lift, x lies in a union of intervals where a linear function of x of slope ±η sits within δ of an integer. There are at most K+3 such intervals in [0,1], each of length at most 2δ/η. All residues together require at most J intervals.

An interval of real length u in normalized coordinates contains at most 1+[6(Nu+1)]^(1/3) labels. To see this, its integer points lie in at most Nu+1 consecutive positions, and for k B3 labels in L positions the elementary signed count gives k²(k−1)≤6L. Thus a single one of the J intervals has μ-mass at most 3/m+(12δ/(λ₀η))^(1/3), where μ is the empirical probability. Since 3J/m≤3/8, their union of mass at least 7/8 proves η≤Bδ. This includes η=0 directly. The rational phase now satisfies

    E|e(bX/q)−e(β)|² ≤ (4+8π²B²) ε

by the triangle inequality in squared form. Choose the qth root of unity closest to e(β). Any other such root has distance at least 2/q from e(β), by root separation and the triangle inequality. For q=1 the exceptional set is empty. For q≥2, multiplication by b permutes the residues, so Markov's inequality gives the single class and the second estimate in (1).

## Sharp threshold

Take N_j→∞, m_j³/N_j→λ>0 and a sequence of frequencies θ_j. If |F_j(θ_j)|→1, (1) yields a bounded sequence of reduced denominators, offsets o(1/N_j), and all but o(m_j) labels in single residue classes. Conversely these conditions imply |F_j(θ_j)|→1 because the occupied class has one rational phase and the residual phase drift is o(1) across the interval.

On a subsequence with constant q, translate the dominant class and divide by q. Its labels are an integer B3 set in at most N_j/q+1 consecutive positions. Hence qλ≤Λ. If N_j||θ_j|| does not tend to zero, take a subsequence bounded away from zero. The conclusion of (1) excludes q=1 there, giving λ≤Λ/2. In fact the frequencies on a further subsequence stay a positive unscaled distance from the integers. Conversely choose maximizers along N_j realizing Λ, dilate their labels by q, and use θ=b/q with gcd(b,q)=1. Their new cubic density tends to Λ/q and their normalized Fourier amplitude is exactly one. Setting q=2 attains the secondary threshold. Thus above half of the extremal density the only frequencies with amplitude tending to one have N_j||θ_j||→0.

The square-root scale in the drift is also necessary in general: for any interval set and sufficiently small real h, centering its phases gives |F(h/N)|≥1−O(h²) uniformly by 1−cos u≤u²/2. Dilation supplies the analogous example at any fixed rational peak. No bound on the value of Λ itself follows from the threshold identity.
