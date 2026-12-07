# The exact degree-only real-kernel relaxation of the fourth moment

Sample the two sides with their normalized positive weights. Put S_ij=2X_ij−1 for the signed orientation, u_i=E[S|i], v_j=E[S|j], μ=E S, α=Var(u), β=Var(v), and P=AB. Write Q for the total mass of alternating directed four-sets. The signed cycle identity of DEGREE_CLASS_COMPRESSION.md gives

    32Q/P² = 1−2μ²−2(α+β)+||K||₄⁴,

where K is the weighted integral operator of S and ||K||₄⁴=tr[(KK*)²].

Consider relaxing the entries to arbitrary real numbers, fixing the complete row and column signed-degree lists u,v. Minimize only the fourth Schatten power in the right-hand side. When αβ>0, its exact minimum is

    μ⁴+α²+β²+2μ²(α+β) + min_k [k⁴+2(α+β)k²+4μ√(αβ) k].

Indeed let F=u−μ, G=v−μ and orthogonally compress K between the spans of (1,F) and (1,G). The prescribed means force its matrix in their standardized orthonormal bases to be [[μ,√β],[√α,k]] for a real k. The compression cannot increase the fourth Schatten power, as follows either by the block expansion in DEGREE_CLASS_COMPRESSION.md or contraction of singular values. Conversely the real kernel μ+F_i+G_j+k F_i G_j/√(αβ) attains that matrix and preserves all prescribed means. Expanding its fourth Schatten power proves the stated minimum. Its unique minimizing k satisfies k³+(α+β)k+μ√(αβ)=0. If one of α,β vanishes, the additive one-sided kernel already minimizes the real relaxation, with k=0 and the same formula. A rank-two optimizer of the real relaxation can have entries outside [−1,1]. Its minimum gives a lower bound for binary orientations and their valid fractional counterparts.

## A rational correction beyond the quadratic bound

Put h=α+β. For h>0 set x=μ²αβ/h² and s=h/(h+x). Then every orientation satisfies

    32Q/P² ≥ (1−μ²)²−2(1−μ²)h+α²+β²−2hx+s³x².

At h=0 the two terms involving x are set to zero. This improves the same quadratic completion without the last term strictly whenever μ≠0 and both degree variances are positive. Use this as a separate two-sided square lower bound if another argument also charges the same signed operator terms.

To see the correction, use the quartic tangent k⁴≥4y³k−3y⁴ for every k,y. Taking the exact minimum in k of the remaining quadratic gives

    k⁴+2h k²+4μ√(αβ)k ≥ −3y⁴−2(y³+μ√(αβ))²/h.

Choose y=−s μ√(αβ)/h. The result is −2hx+s³x²[4−3s−2s³x/h]. Since s³x/h=s²(1−s)≤1−s, the bracket is at least 2−s≥1. Substitution into the signed four-set identity gives the rational inequality. The unique-root formula above retains the best possible real-kernel correction. The rational version uses no root isolation.

Run `node verify_degree_kernel_optimum.mjs`. The executable computes Q directly from four-sets and all normalized marginal moments separately using reduced BigInt rational arithmetic. It checks the rational consequence on every matrix through 3×4 under three weight choices. Among 14,256 orientations, 13,176 have a strictly positive correction.
