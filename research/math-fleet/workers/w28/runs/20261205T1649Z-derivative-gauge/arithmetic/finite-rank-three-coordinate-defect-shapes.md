# A three-variable limit on concentrated small-defect shapes with finitely many required witnesses

Fix 0<x<1, η∈(0,1) and L≥1. Write P=P⁺(m)=p and let r be the second largest prime of the positive, squarefree, eligible terminal m, so P≤T_m. Assume T_m≤P^L. For K=K(η,L) as in finite-rank-polynomial-horizon-witness-upper.md, assume that at least K of the earlier primes are ≥P^η. This result allows every gap r<p. It applies to arbitrary positive values of the true ratio Δ=e_m/e_(m/(rp)), on either side of any fixed-power threshold.

Use the same fixed narrow bands of log q/log P and mark s sufficiently many earlier primes from one band; at least one such choice exists, and one may count all choices in the upper bound. Delete them and the last pair r,p to obtain C, t=T_C. Write Z for the smallest chosen dyadic prime scale. Then t≈Z, including when T_m has its smallest possible order P: the log-loss sum from the s+2 deleted primes is ≍1/Z, while 1/T_m≤1/P≤1/Z. Since r itself is at least P^η, the scales of r,p,T_m and t have comparable logarithms, and P⁺(C)≤t^A for a fixed A>1/η and large t. The deletion preserves t≤T_m≤X exactly at any fixed original horizon X.

For each core C prescribe an arbitrary set E_C⊂R³ of allowed triples

    (log r/log t, log p/log t, log T_m/log t).                       (1)

Only its intersection with a fixed bounded box, depending on η,L,x, is relevant. Write E^[h] for the open h-neighborhood in the maximum norm. For t large the entire positive jth weight charged to this specific C from selected terminals satisfying (1) in E_C is

    ≪_(x,η,L,j) (V_0(C)+V_j(C)) vol(E_C^[c/log t]),                 (2)

with a fixed c depending only on the bounds; one may take the neighborhood after intersecting with the relevant fixed box. This bounds all marked multiplicities, not only a single selection per terminal.

Indeed on each fixed dyadic cell for r,p,T_m, apply the positive local interval estimate (2) of finite-rank-polynomial-horizon-witness-upper.md to the s marked earlier primes. The factor T_m in V_j is canceled by the O(t/T_m) normalized probability, uniformly in C,r,p. The designated minimum mark has O(1) possible dyads and harmonic weight O(1/log t). All the other s−1 marks have total unrestricted harmonic weight O(1) each across their eligible power ranges. The two fixed dyads for r,p each have harmonic weight O(1/log t), independently of their relative sizes. The weight per fixed three-dimensional cell is consequently O((V_0(C)+V_j(C))/(log t)^3). The powers-of-two cells in the scaled coordinates each have volume (log 2/log t)^3 and disjoint interiors. Every cell meeting the allowed set lies entirely in its c/log t neighborhood for c>log 2. Summing yields (2). An arbitrary set is allowed since its open neighborhood is measurable.

If sup_(C:T_C≥Y) vol(E_C^[c/log T_C])→0, the total mass over all eligible terminals for which some allowed marking exists is o(1+S_0(X)+S_j(X)) whenever the denominator diverges, for every interior x. This follows from the unconditional polynomial-cutoff pool estimate and the finiteness of bounded core times under the cutoff. Under bounded upper symmetric density use S_j alone whenever divergent. The same conclusion holds for the magnitude of the signed sum and for the integrated marked multiplicity. For a quantitative O((log t)^(−1)) volume bound the zeroth moment is absolutely finite under bounded upper density, by the prefix argument in the companion note. For O((log t)^(−1−b)) with fixed b>0 the first moment is absolutely finite there as well.

The true defect can replace the time coordinate. Put y=rp/(r+p−1). The inverse identity is

    Δ=rp(y−1)/(xT_m+y).

Here y≈r, r→∞ since r≥P^η, and xT_m+y≈_x T_m on the whole sector T_m≥P. Therefore

    log Δ/log t = 2 log r/log t + log p/log t − log T_m/log t
                    + O_x(1/log t).                                  (3)

This is a fixed invertible linear change in the three normalized coordinates up to O(1/log t). The neighborhood bound holds for the alternative charts with log Δ/log t as third coordinate, after enlarging c by a fixed amount. For example Δ in [c_1 P^(−λ),c_2 P^(−λ)] at any fixed λ≥0, 0<c_1<c_2, imposes a single bounded-width slab and hence contributes an absolutely finite zeroth moment under bounded density, for arbitrary top-pair gap. Allowing |log Δ/log P+λ|→0 gives o normalized mass. A second independent bounded-width restriction such as cP^θ≤r≤C P^θ, 0<θ≤1 fixed, gives an absolutely finite first moment. More generally any fixed compact three-dimensional null set gives the small-order conclusion, as do moving sets with the stated uniform neighborhood decay. The result leaves bounded-witness terminals and diffuse three-dimensional distributions outside its removal conclusions.
