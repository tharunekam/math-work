# Exact finite corridor stages from heights 80 through 327

The file finite-pressure-slab-80-327-step1.json covers every height h=80,...,327 and every integer 3h+1≤s<ceil(64h/7). It contains 309,876 successful gates. The following argument turns the per-height sums into sufficient lower-height startup thresholds. It uses the pressure proof for charged signed digits in FINITE_STARTUP.md, the finite implementation audited in FINITE_PRESSURE_AUDIT.md, the separated heavier-side theorem, and the all-length slope-15/4 signed center bridge.

Put m=h−1, B/Q=2^s, W=2^w, D=2^l, c=s−w≥1 and R=W/D≥1. Let V(n,k) count binary n-bit words of weight at most k and let V(n,k)=0 if k<0. The residual alphabet has M=Σ_{i=0}^m V(s,i) elements. In high W-block q≥0 the number of residuals is

a(q)=V(w,m−b−popcount(j)), where q=b·2^c+j and 0≤j<2^c.

Set a(q)=0 for q<0. The low-word families in adjacent blocks are nested. Therefore the maximum W-window mass within any D-bin of starting positions in block q is at most max(a(q),a(q+1)). There are R bins per block and Σa(q)=M, giving S₁≤2RM and S₂≤2RΣa(q)².

If d=floor((w−m+1)/m)≥2, the termwise inequality binom(w,i−1)/binom(w,i)=i/(w−i+1)≤1/d for i≤m shows V(w,k−1)≤V(w,k)/d for all k≤m. It follows by multiplying over independent high bits and summing over b that

Σa(q)² ≤ V(w,m)² (1+d⁻²)^c / (1−d⁻²).

If b counts the allowed positive center differences below D, the established pair constraint bounds covered sites by S₁+√(4bS₂). Thus D>2M and the strict integer equivalent of

R(D−2M)² > 8b V(w,m)² (1+d⁻²)^c / (1−d⁻²)

suffice. For these signed-count gates l≤s−h−2. A protected q-term prefix of the separated side has dimension at least s−l+2q−2≥3q+1 for q<h. The physical mask allowance is (4/3)DQ. The number b comes from the minimum of three certified finite pressure upper bounds and the uniform charged-pressure bound. Each is an upper bound in its own right.

For dense cases take l=min(w−2,ceil(15h/4)−6). The bridge makes b=0 and requires only strictly lower protected ranks with dimension at least s−l+T(q). The stored guard T(q) is ceil(15q/4)−5 for q≥7, and T(3),T(4),T(5),T(6) are 7,8,15,19. Since c≥2, s−l≥4. These dimensions meet the established smaller-row guards (with room at or below the common lower-height bound). For q≥7 one has T(q)≥3q+1, and the stated low guards suffice for q≤6. Here D>2M alone suffices; the mask allowance is (3/2)DQ.

Every accepted stage pays WQ, the mask allowance, and 2^h Q for fractional refinement. Adding all three is conservative. Same-height recursion increases s, and smaller-height recursion lowers h. Thus no pair (h,s) repeats along a dependency chain. The sparse cone supplies the earlier room 3/64 at all s≥ceil(64h/7). One may bound any remaining path by the sum over all pairs with target height at least the chosen cutoff. Every amount in the receipt is an exact rational multiple of B. Boolean success and the source hashes are recorded independently of diagnostic decimals.

| First slab height | Last required explicit height | Stage sum from there through height 327 | Sufficient common lower base when followed by the certified infinite tail |
|---:|---:|---:|---:|
|88|87|0.0133212926…|0.9689|
|89|88|0.0112938707…|0.9709|
|90|89|0.0096095402…|0.9726|
|95|94|0.0049071095…|0.9773|
|101|100|0.0020086327…|0.98|

The last column uses the exact total from ../weighted-tail/transient-startup-receipt.json at heights h≥328. The combination can be performed by adding both stage sums and the common base, and requiring the result to be strictly below one. The gap, if any, in the lower heights and the Lean formalization remain independent obligations.

Reproduce all rows with `python finite_pressure_slab.py 80 327`. The output includes the SHA-256 of every pressure input, the source, and a streaming digest of every complete stage choice and rational expenditure.
