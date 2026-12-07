# A cross-scale contraction test for the corrected collision energy

Let 0≤a₁<a₂<… satisfy a_i≤D i³ for all sufficiently large i. Write F_N(θ)=Σ_{i≤N}exp(2πia_iθ) and use the corrected quantity J(N) from LinearCollisionDensity.md. The following moving-scale test only assumes J(N)=o(N²). In particular it holds when J=0 and when J(N)=O(N).

Use the continuous rank interpolation P(v)=a_⌊v⌋/v³ for v≥1, defining it boundedly at smaller ranks. Sample v with logarithmic measure dv/v in any sequence of intervals [M,N] whose logarithmic widths tend to infinity. In any stationary subsequential law of these rank dilations, write P(1) and P(t) for the jointly sampled limiting prices at v and tv. Bounded measurable processes can equivalently be tested by the t-integrated formula below using truncated continuous nonnegative costs. Monotonicity of a permits the usual Helly limit of the nondecreasing normalized quantile t↦a_⌊tv⌋/v³, so its discontinuities affect a null set of t. The log-dilation invariance gives E P(t)=E P(1)=:P̄ for almost every t>0.

**Cross-scale test.** With w(t)=sqrt((1/t+1)/2),
```
∫₀¹ w(t) E[(P(1)−t³P(t))^(−1/2)] dt ≤ sqrt(3).                 (1)
```
Here an atom at zero increment has infinite cost. This inverse moment compares two different ranks in the same row. It can detect concentration of actual rank increments even when a one-point distribution of prices alone gives no test.

Define K(t)=w(t)/sqrt(1−t³), I=∫₀¹K(t)dt, Y_t=(P(1)−t³P(t))/(D(1−t³)), and Φ(y)=y^(−1/2)−3/2+y/2. Then Φ≥0 by convexity, and
```
∫₀¹ K(t) E[Φ(Y_t)] dt ≤ sqrt(3D) − I − (I/2)(1−P̄/D).           (2)
```
At D=2, choose t independently of the moving scale with density K/I. Then the chance that the actual rank increment is at most 1/16 of 2v³(1−t³) is **strictly less than 8%** in every stationary law. Indeed Φ(1/16)=81/32 and Φ decreases to its minimum on (0,1]. The exact rational summation in verify_contraction_kernel.py gives 2.0393250<I<2.0393507. If a bounded-cubic row violates (1) or its 8% consequence in a moving limit, then limsup J(n)/n²>0. This is an obstruction conditional on an observed contraction distribution. A coefficient-two cap by itself has not been excluded.

## Endpoint charging with a quantified collision error

Fix B>2, take n=⌊Bm⌋ and for m≤i,j≤n set v_ij=sqrt((1/i+1/j)/2). Set h=⌈ηm³⌉ for fixed 0<η≤1. Smooth the signed pair difference cloud
```
V(s)=h^(−1) Σ_{i,j=m}^n v_ij 1_[a_i−a_j,a_i−a_j+h](s).
```
The kernel in ∫V² is K_h(d)=(1−|d|/h)_+/h, with integral and integer sum both one. Its discrepancies have two positive and two negative coordinates. The contribution of rows sharing a site between the positive and negative sides is O_B(n³/(mh)), since there are at most four ways to choose shared positions, at most n³ assignments, weights ≤1/m, and K_h≤1/h.

For a primitive row with no cross-side coincidence, fix any one of its four coordinate indices i and look at the other three. They represent a proper signed value a_i±d by an unordered positive pair and one negative site, with at most two positive orders. The relevant side order follows by moving the fixed coordinate across the equality, and K_h is symmetric. Write r(x) for the number of unordered proper signed records at x among the first n sites, and R=Σ_x(r(x)−1)_+. For any fixed i we thus bound the weighted sum over d of the number of available primitive rows by 2(1+R/h). Apply v_ij v_kl ≤(1/i+1/j+1/k+1/l)/4 and sum:
```
∫ V² ≤ 2[Σ_{i=m}^n 1/i] (1+R/h) + O_B(n³/(mh)).
```
For an arbitrary row, each unordered pair of distinct proper records at a common x gives two different equal-sum triples and two marked sites, by crossing the negative sites. The inverse is determined by the marked terms, so there are at most 9 choices per unordered multiset collision. This remains an upper bound even when the triples contain a common site and the lower-order relation is padded. Hence R≤Σ_x binom(r(x),2)≤(9/2)(E₃−T₃), using the ordered Fourier excess notation of LinearCollisionDensity.md. Its exact padding formula gives E₃−T₃≤9nJ(n) for n≥2. Thus R/h=o_B,η(1) under J(n)=o(n²). Consequently ∫V²≤2log B+o_B,η(1).

On Sidon input there is also an exact reconstruction identity at every order h₀≥3 under the hypothesis B_(h₀−1): sum binom(r(x),2) equals the sum of |supp U| |supp V| over unordered distinct equal h₀-sums {U,V}, with r counting proper (h₀−1)-positive, one-negative records. All such U,V have disjoint supports. For each u∈U, v∈V the crossed records are (U minus one u,v) and (V minus one v,u). The record equality is at x=sum(U)−u−v. This bijection also accounts for repetitions inside U or V. The general non-Sidon estimate above only uses its injective direction with bounded markings.

## Taking the rank limit

Use the symmetric test g(s)=max(h,|s|)^(−1/2) on |s|≤(D+2)n³ and zero beyond. Its squared norm is 2+2log((D+2)n³/h)=6log B+O_D,η(1). Every smoothed pair contributes ≥v_ij/sqrt(|a_i−a_j|+h). The i<j and j<i terms have the same lower estimate. Cauchy–Schwarz gives
```
2 Σ_{m≤i<j≤n} v_ij/sqrt(a_j−a_i+h)
   ≤ [(2log B+o(1))(6log B+O_D,η(1))]^(1/2).
```
After dividing by 2 log B, the left side averages w(i/j)/sqrt((a_j−a_i)/j³+h/j³) with discrete measure (1/j)·(1/j) over j and i, respectively. For a fully bounded first passage restrict t to [δ,1−δ] and use a bounded continuous decreasing function of the increment below (z+2η)^(−1/2). Omitting the first log(1/δ)+O(1) units of a logarithmic block then ensures i≥m; the fixed cutoff bounds the cost of all lost ranks uniformly in the block start. At fixed B the rank sums tend to the continuous integrals for this truncated test as m→∞: the quantile a_⌊tv⌋/v³ is monotone in t, with bounded range on compact t-intervals. For v in a rank cell [j,j+1) the normalized quantiles are obtained by dilating t by v/j=1+O(1/j) and multiplying by 1+O(1/j); the bounded monotone quantile and continuity of the truncated test make the integrated discrepancy o(1). This justifies the interpolation without regularity assumptions on the gaps.

Tile a long moving logarithmic interval by full blocks of width log B, discarding at most two incomplete blocks for bounded tests. The estimates hold uniformly once m is large for fixed B,η,δ. First let the full interval become long, then B→∞. Finally send η,δ to zero and the bounded test up to z^(−1/2), using monotone convergence. This proves (1). In a stationary limit the bounded price implies E(P(1)−t³P(t))=(1−t³)P̄ for fixed interior t. Apply this on compact subintervals before taking endpoints; (2) follows. The finite negative-kernel integral is evaluated by t=sin² θ, then x=tan(θ/2). The integrand becomes (2/(1+x²))sqrt(2(1+t)/(1+t+t²)) on [0,1], a decreasing function. The companion script takes lower and upper integer-square-root Riemann bounds.
