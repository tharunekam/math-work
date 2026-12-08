# A fixed four-group comparison at order 45

Let A(f) have entry f(|i−j|), and let P be the exact permanent for the natural ordering. Partition the columns into intervals of lengths (17,5,6,17). All table values are lower bounds for the natural logarithm of per(A(f))/P.

Choose a reference b and positive integer column weights c. Put M_ij(x)=c_j x(|i−j|) and s_ig(x)=Σ_{j∈g} M_ij(x). The fixed group-count coefficient Z is the coefficient of ∏_g t_g^{k_g} in ∏_i Σ_g s_ig(b)t_g. Give every assignment of rows to groups with these exact counts probability proportional to its product of reference group sums. Its i,g marginal is μ_ig. The prefix and suffix coefficient arrays in the implementation compute μ_ig as an exact quotient. Each row sum is one and each group sum is k_g.

For a test profile f, put S_ij=μ_ig M_ij(f)/s_ig(f). Its columns have deficits e_j=1−Σ_i S_ij. In each group take L_g=Σ_i min_{j∈g} S_ij. When L_g>0 and every e_j≥−L_g, set R_ij=S_ij+e_j min_{t∈g} S_it/L_g. The diagonal stays zero. Every group sums to its target across rows, so Σ_{j∈g} e_j=0. Thus R is nonnegative, has column sums one, and preserves each row-group marginal. A group with zero deficit in every column needs no repair.

Apply the worker’s established group coefficient-capacity bound. In the original group coefficient at any positive column tilt x, the fixed law on row assignments bounds its logarithm below by log Z plus the sum of μ-weighted log ratios of group sums. Apply the log-sum inequality in each row group using R_ij/μ_ig. Subtracting Σ_j log x_j cancels the tilt because R has column sums one. Taking the capacity infimum gives

log(per(A(f))/P) ≥ log[Z ∏_g k_g!/(P ∏_j c_j ∏_g k_g^{k_g})] + Σ_ig μ_ig log(s_ig(f)/s_ig(b)) − Σ_ij R_ij log(R_ij/S_ij).

The inequality log u≤u−1 bounds the last sum by Σ_{ij:S_ij>0}(R_ij−S_ij)²/S_ij. Since (min_{t∈g}S_it)²/S_ij≤min_{t∈g}S_it, this is at most Σ_g Σ_{j∈g} e_j²/L_g.

The implementation first rounds μ down and up in units of 10^-8, then again rounds each S_ij outward. It uses the worst squared endpoint of each deficit and a lower bound on L_g. It checks all Number integer divisions by both adjacent integer inequalities. For rational a/b>0, let t=(a−b)/(a+b). Use 2(t+t³/3) as a log lower bound if t≥0. If t<0, also subtract 2|t|⁵/[5(1−t²)], bounding the whole remaining series. Every signed operation is rounded downward in units of 10^-12.

Exact tests at order 45 cover every energy-28 relabelling supported in the first eleven bands, 4,198 profiles. A separate unrestricted calibration selected midpoint ranks floor((2j+1)N/1024) for j=0,…,511 in each energy's lexicographic order. The 28 shell passed 511 such tests and each of 30,32,34,36 passed 512. Those sample counts do not exhaust the unrestricted shells. The underlying frozen-law comparison is part of the existing W853 argument. This packet changes its implementation, rounding and applications.
