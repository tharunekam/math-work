# A uniform comparison for permutations of the innermost positive distance bands

There is an absolute constant c>0 such that for K≤cn every nonidentity permutation of the K smallest positive bands of the distance matrix strictly increases its permanent. One may also permute the K farthest bands independently at the same time. The weights in each of the two groups must stay in that group. The estimates give effective constants, though no effort is made here to optimize c.

Use 1-based indices. Let A=A(t) be the interpolation between the natural and permuted matrices. Let δ_d=f(d)−d, S=Σ|δ_d| and L=Σδ_d². Only the two indicated groups move, so S≤2K² and S²≤2K L. All bounds below are uniform for t∈[0,1]. It suffices to consider K≥2 and K≤n/16. Write C_ij for the single-deletion permanent and M=min C_ij>0. The latter positivity follows from Hall as in the outer-band proof.

### Bounds for rectangular differences of cofactors

Every unscaled entry at distance ≥n/8 is at least n/8. Apply the two-edge insertion argument from the outer-band note inside any one- or two-deletion minor: at least n/4 eligible edges of a positive smaller matching have both inserted weights ≥n/8. In fact the count is ≥n−3−2(n/4+1)≥n/4 for n≥20. Each insertion multiplies its weight by at least n/64 and the matching recovers the inserted edges. Consequently deleting one more row and column costs at most a factor 256/n² in the upper bound for the smaller permanent. To compare two single-deletion minors differing in one deleted row, use their common Laplace cofactors and the crude entrywise difference bound n. The ratio is at most 257, and similarly for a changed column. Thus every C_ij is ≤257²M. Uniformly every two-deletion minor is O(M/n²) and every three-deletion minor is O(M/n⁴).

For distinct a,b and distinct j,k put R(a,b;j,k)=C_aj+C_bk−C_ak−C_bj. Expand each term on its row and column among these two pairs that have not already been deleted. If those row and column use their common entry, the net term is the corresponding signed rectangle of A times the common two-deletion minor. Otherwise, fixing an exterior row v and column u gives a signed product of the row difference A_au−A_bu and the column difference A_vj−A_vk times a common three-deletion minor. The two pairs of indices may overlap: row and column deletions are separate. Hence

    |R(a,b;j,k)|/M ≤ C [ |A_aj+A_bk−A_ak−A_bj|/n²
                       + (Σ_u|A_au−A_bu|)(Σ_v|A_vj−A_vk|)/n⁴ ] .   (1)

Here and below C denotes an absolute constant. A row displacement of d costs at most nd+4S in its entrywise absolute sum, and the same holds for columns. The natural entries are d-Lipschitz under that displacement. Each of the two varying rows has total perturbation at most 2S. Also the difference between two individual entries in the same row at column separation ℓ is bounded by ℓ+2K.

### Diagonal sums

For 1≤d≤K set F_d=Σ_{i≤n−d} C_{i,i+d}. Define B(a,b)=C_aa+C_bb−2C_ab=R(a,b;a,b), using symmetry, and write

    F_d = G_d − Z_d/2,
    G_d = (1/2)Σ_{i≤n−d} (C_ii+C_{i+d,i+d}),   Z_d=Σ_{i≤n−d}B(i,i+d).

G_d−G_{d+ℓ}≥ℓM whenever d+ℓ≤K. Indeed the shorter sum drops ℓ diagonal entries at each end, each with factor 1/2. For |a−b|≤K, (1) yields |B(a,b)|/M=O(K/n²+K²/n²), since S≤2K². More precisely when a=i, b=i+d, and e=i+d+ℓ,

    B(a,e)−B(a,b)=B(b,e)+2R(a,b;b,e).

For both rectangles on the right of this equality the column separation is ℓ and the row separation is at most K. Their entry rectangles have magnitude ≤2(ℓ+2K), and their two absolute sums are at most nK+4S and nℓ+4S. Thus (1), summed over the at most n common i, costs at most

    C M [ (ℓ+K)/n + (nK+4S)(nℓ+4S)/n³ ]
       ≤ C' M [ Kℓ/n + KS/n² ] .

The at most ℓ dropped terms B(i,i+d) satisfy the preceding bound and fit the same estimate. In particular, there is an absolute C₀ such that

    (F_d−F_{d+ℓ})/M ≥ (1−C₀K/n)ℓ−E,     E=C₀ KS/n².       (2)

### Rearrangement

Choose c sufficiently small that C₀c≤1/2. Let Y_d=F_d/M+d/2. By (2), U_d=max_{j≥d, j≤K}Y_j is nonincreasing and 0≤U_d−Y_d≤E. On the inner group Σδ_d U_d≥0 by rearrangement, while −Σdδ_d=(1/2)Σδ_d². Consequently

    Σ_{d≤K}δ_d F_d/M ≥ (1/4)Σ_{d≤K}δ_d² − E Σ_{d≤K}|δ_d|.   (3)

For the optional far group use r=n−d and H_r=Σ_{i≤r} C_{i,n−r+i}. The comparison in the outer-band proof applies with the same global M and the total S. Each new term is ≥M, and changing the deleted column by ℓ costs at most C M(nℓ+4S)/n². It follows that (H_{r+ℓ}−H_r)/M≥ℓ/2−C KS/n² after again reducing c. Its nondecreasing envelope gives (3) with the far indices, using the reversed order r.

Adding the inequalities bounds half of the permanent derivative divided by M below by L/4−C₁KS²/n² ≥ (1/4−2C₁c²)L. Taking c smaller if needed makes this positive for every nonidentity choice. Integration proves the assertion. The argument does not address unrestricted movement between the two groups or changes to intermediate bands.

This argument builds directly on the explicit two-edge insertion and cofactor comparison in [the outer-band proof](positive-fraction-outer-bands.md).
