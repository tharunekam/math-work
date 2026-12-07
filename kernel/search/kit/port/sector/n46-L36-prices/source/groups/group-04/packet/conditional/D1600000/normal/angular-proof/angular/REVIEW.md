# Independent high-degree coefficient enclosure for orders 100 through 109

Let e_k be the k-th elementary symmetric polynomial. If z∈C^n satisfies
Σz_i=0 and Σ|z_i|²=n, the independent direct verifier proves

    |e_k(z)|² ≤ 1.730128 binom(n,k)                     (0≤k≤n),
    |e_k(z)|² ≤ 1.373968 binom(n,k)                     (7≤k≤n−7),

for every 100≤n≤109. This supplies both constants 1.751 and 1.383 used in the signed direct comparison without taking the archived coefficient table as an input.

Put r²=k/(n−k), s=k(1−k/n) for 0<k<n. By Cauchy's coefficient formula the square root of the normalized coefficient is bounded by the product of the square root of

    C(n,k) = n^n / [k^k (n−k)^(n−k) binom(n,k)]

and the angular mean of Q(θ)=Π_i |1+r e^(iθ)z_i|/(1+r²)^(n/2).
Write x_i=|1+r e^(iθ)z_i|²/(1+r²)−1. Their sum is zero. For x>−1, [x−log(1+x)]/x²=∫₀¹ t/(1+tx) dt is decreasing in x, including its continuous value at zero. With L=||x||₂, all x_i≤L, so

    Q≤f(L),  f(t)=sqrt(1+t) exp(−t/2).

This holds also when a factor vanishes. In real coordinates x=u+v cosθ+w sinθ and ||v||²+||w||²=4s. Orthogonal changes of angular phase and physical coordinates put its two variable directions into singular axes of lengths R₁,R₂. Discarding any perpendicular offset decreases the squared length. Write T=2sqrt(s) and h(y)=f(sqrt(y)); for y>0, h′(y)=−h(y)/[4(1+sqrt(y))], so h is decreasing and convex including its continuous extension at zero. Jensen with weights R_i²/T² gives an upper angular average of a convex combination of the averages of f(T|b_i+cosθ|), after a phase adjustment on each axis. Terms with zero weight can be omitted. The integration is invariant under b↦−b, and for b≥1 the integrand is bounded by the one at b=1. Hence the one-dimensional majorant is

    sup_{0≤b≤1} (1/π)∫₀^π f(T|b+cosθ|)dθ.

For each fixed k use the smallest T at n=max(100,2k) in its whole group; T increases with n and f decreases. The prefactor C(n,k) is evaluated independently for each actual n. Both expressions are unchanged when k is replaced by n−k. Endpoints k=0,n follow from e₀=1 and AM–GM.

The verifier uses 768 equal angle cells, 256 closed offset cells, and f rounded upwards in units of 10⁻⁶. It rounds the argument down to the mesh 1/512. Machin's identity and alternating Taylor series enclose all angle endpoints; the next cosine term and one coordinate mesh unit cover the Taylor and π errors. Each table value uses a positive degree-76 Taylor lower bound on exp and an integer square root rounded up. In each angle cell cos decreases, so both endpoints and the offset interval give a lower bound on |b+cosθ| for all points there. Finite Number products in the lookup indices are checked as safe integers; the index is corrected against its exact integer defining inequalities. All factorial comparisons are integer. The computation uses no W853 scale arrays or precomputed angular tables.

Run `node angular-100.cjs`. The global worst reported bound is at (109,2); the interior worst is at (109,7). These are maxima of the certified upper enclosures and do not assert equality for any particular centered vector.

For a centered real signed covariance B use the PSD marginal |B|. Standard circular Gaussian pairing and Cauchy–Schwarz turn the homogeneous bound into a degree-k coefficient upper K h_k(|B|), where h_k is the complete homogeneous polynomial of the eigenvalues. The normalization cancels exactly: with gaussian marginal Z, E||Z||^(2k)=k! h_k(|B|), and (n^k/(n)_k) binom(n,k) k!/n^k=1. For centered complex M, a thin SVD M=UΣV* gives marginals UΣU* and VΣV* and the same bound K h_k(σ(M)); see the companion signed-diagram review. The optional command `node angular-100.cjs 50 50` outputs every n=50 degree, using e₁=0 without applying that identity to its reflected saddle degree. The general centered angular method and earlier W853 finite bound are recorded in ecb1a2e3f6a291b3ce2efe5399e1f1e747ccb588. This note supplies an independent arithmetic check of the cutoffs used in the primary N100 replay.
