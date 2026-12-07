# A finite-support remainder after optimal degree compression

Retain the signed edge orientation and normalized weighted spaces from DEGREE_KERNEL_OPTIMUM.md. Let n_A,n_B≥2 be the support sizes, μ the overall signed mean, α,β the signed-degree variances, h=α+β and γ=1−μ²−h. Assume αβ>0 and define C=E_ij[S_ij(u_i−μ)(v_j−μ)], k=C/√(αβ). Then k²≤γ. Put m=min(n_A−2,n_B−2)+1_{n_A>2}+1_{n_B>2}. If m>0,

    32Q/(AB)² ≥ (1−μ²)²−2(1−μ²)h+α²+β²
                   +k⁴+2h k²+4μC+(γ−k²)²/m.

At m=0 the last term is zero and γ=k². One may minimize the right-hand side over |k|≤√γ, replacing C by k√(αβ), to obtain a degree-only necessary inequality with the finite-support effect retained. All terms for an actual matrix can be evaluated without roots via k²=C²/(αβ). Whenever one support has size at most seven, m≤7 irrespective of the other support size.

To prove this, project on each side onto the span of its constant and normalized degree as in DEGREE_KERNEL_OPTIMUM.md. The compressed 2×2 block T_11 has entries [[μ,√β],[√α,k]]. Since S²=1 pointwise, the total squared Hilbert-Schmidt norm is one. The sum of the squared Hilbert-Schmidt norms of the three remaining blocks is 1−||T_11||₂²=γ−k². The two off-diagonal blocks have rank at most one. Indeed all of K1 and K*1 already lie in the two chosen subspaces, so the constant row or column coordinate of each off-diagonal block vanishes. An off-diagonal block is zero if its complementary dimension is zero. The last block has rank at most min(n_A−2,n_B−2). Thus the total number of nonzero singular values of those three blocks, counting multiplicities across blocks, is at most m.

The fourth Schatten power of the full operator dominates the sum over the four blocks: discard off-diagonal terms of the Frobenius square of KK*, then use nonnegative cross traces of positive-semidefinite Grams for each of its two diagonal blocks. By Cauchy the sum of fourth powers for the three omitted blocks is at least (γ−k²)²/m whenever m>0. Add the exact fourth power of T_11 and use the signed cycle identity. The argument charges the parts of the signed operator orthogonal to the degree projections and gives a separate simultaneous two-sided bound.

Run `node verify_degree_kernel_rank.mjs`. The executable computes oriented four-sets and normalized signed mixed moments with reduced integer fractions. Across 14,256 matrices, 13,704 have nonzero degree variances on both sides and 12,672 yield a strictly positive remainder.
