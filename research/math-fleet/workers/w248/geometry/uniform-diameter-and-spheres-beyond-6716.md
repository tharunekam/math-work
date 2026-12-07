# Every level has almost a whole translation circle past 6.7169 log n

For the four original signed generators of SL(2,Z/n), uniformly as n tends to infinity, **n-o(n) distinct positive translations T^k** lie at distance greater than floor(6.7169 log n). The same holds for their negative central signs. In particular

    liminf diameter(G(n))/log n ≥ 6.7169.

The all-level value exceeds 2/log α=6.695887..., even though that smaller threshold is sharp up to bounded error for the very first translation outside the integral rays. The shortest few nonpure lifts and the whole-circle population are different quantities.

The argument also gives the following **individual original sphere** lower bounds at every sufficiently large n:

| d | Lower bound for g_n(d) |
| --- | --- |
| floor(6 log n) | ≫ n^1.444 |
| floor(6.70 log n) | ≫ n^1.010 |
| floor(6.71 log n) | ≫ n^1.004 |
| floor(6.716 log n) | ≫ n^1.0004 |
| floor(6.7169 log n) | ≫ n |

The same bounds hold for the full exterior of B(d). These results place points in the genuine signed spheres beyond the doubled-log norm scale without excluding exceptional moduli. Ordering adjacent spheres remains unresolved.

## The integral norm moment

For θ>0 and ρ>1 suppose Z=Σ_(k≥1) λ_k^θ ρ^(-(k+1))<1, with λ_k=(k+√(k²+4))/2. Then Σ_W ||W||₂^θ ρ^(-|W|)<∞ over the signed integral group. In the uniquely oriented positive core the two run types alternate once the first is chosen; there is no extra binary factor per run. For run lengths k_i, the operator norm is at most ∏λ_(k_i), and the signed distance is at least Σ(k_i+1)−1. Sum the two possible starting kinds, the finitely many orientations/signs, and then the geometric series in Z. The zero-coordinate boundary families also converge. It follows that the number of integral matrices of length ≤d with norm at least L is O_(θ,ρ)(ρ^d/L^θ).

For a nontriangular integral matrix of length ≤d reducing to any T^k we proved n²≤(2K+8)||W||+2, with longest run K≤d, at 7cfe50fb0a9c5f1d220ff6ce4694407abf0d5db7. Its norm is therefore ≫n²/(d+1). The signed negative class is treated projectively by choosing the other central sign. Thus, across the **entire** finite translation circle, the number of exponents reached in B(d) is at most

    2d+1 + O((d+1)^θ ρ^d n^(-2θ)).

The first term accounts for all genuine pure integral translations. Choose θ=91, ρ=679500000000. The exact certificate below proves log ρ<27.24465 and Z<1. At c=6.7169 one has c·27.24465<183, so the second term is o(n) at d=floor(c log n).

## Entire primitive-column fibers and individual layers

Take all primitive columns u with ||u||≤H, where H is a small constant multiple of n^s for 0<s<1. They give ≫H² distinct modular columns, each having exactly n signed completions. The case s=0 uses one fixed column. If a short integral lift W of a completion satisfies We₁=u exactly, at most 2d+1 such finite points occur per column. If the signed reduction gives that column but We₁≠u, the stronger intermediate estimate in 7cfe50fb gives

    n²≤8(K+3)||W||₂ ||u||,    hence    ||W||₂ ≫ n²/((d+1)H).

There are at most O((d+1)^θ ρ^d H^θ n^(-2θ)) such integral endpoints **in total across the chosen columns**; each integral word product reduces to one physical matrix. Therefore the exterior contains ≫nH² points whenever

    c log ρ + (θ−2)s < 1+2θ.

The table uses (θ,ρ,s)=(42,322320,0.222) at c=6 and (91,679500000000,s) with s=0.005,0.002,0.0002,0 at the other four displayed c. Every inequality is strict, so fixed logarithmic factors are absorbed. The original graphs form a uniform congruence expander family. The boundary of B(d−1) gives g_n(d)≫min(|B(d−1)|,|E_n(d−1)|). In this whole table even the elementary injective inner ball suffices: at any fixed coefficient just below 1/log α it has size of order φ^r=n^(1.61...−o(1)), larger than all the listed powers. See also the complementary direct column estimates in 4ab30c024a2b99ed9cce7059028b0a9cc911d301.

## Exact arithmetic for the constants

The standalone run-norm-moment-certificate.mjs uses only integer arithmetic. For k=1,...,16 it bounds λ_k above with a rational ceiling for √(k²+4); each term is rounded upwards to a multiple of 10^-15. From k=17 it uses λ_k≤k+1 and bounds the tail by twice its first majorant because 2·19^θ<18^θρ. It certifies Z≤0.999921661874186 at θ=42 and Z≤0.999500108329477 at θ=91. Taylor lower sums for exp with 110 terms certify log(322320)<12.68331 and log(679500000000)<27.24465. The final exponent margins use rational multiplication.
