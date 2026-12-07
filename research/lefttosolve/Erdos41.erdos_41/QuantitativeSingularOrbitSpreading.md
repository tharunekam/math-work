# Quantitative spreading of a singular modulation orbit in any basis

On a compact physical profile μ assume the sixth restriction estimate ∫|widehat(hμ)|⁶≤A||h||₂⁶ for every h. Fix bounded unit f supported on a compact set K of Lebesgue measure zero, and a Bessel family (v_j) with Σ|⟨x,v_j⟩|²≤b||x||². Let N_T be the number of cells in the half-open grid of mesh 1/T which meet K, taking the finitely many endpoint cells as occupied. Set a_T=N_T/T, which tends to zero by compactness and the shrinking-neighborhood criterion. For p_j(t)=|⟨exp(2πitx)f,v_j⟩|² and all large T,

    (1/T)∫₀ᵀ Σ_j p_j(t)³ dt ≲ a_T(1+log(1/a_T)),
    (1/T)∫₀ᵀ Σ_j p_j(t)² dt ≲ [a_T(1+log(1/a_T))]^(1/2).

Constants depend on A,b,||f||∞. For each occupied mesh cell of left endpoint x₀ take the m polynomial multiples f(x)1_cell(x)(T(x−x₀))^k, 0≤k<m. Their joint span E has dimension at most mN_T. For 0≤t≤T the Taylor polynomial for exp(2πit(x−x₀)) gives uniform L² approximation to the orbit by E with error ≤exp(2π)(2π)^m/m!. Taking m=O(1+log(1/a_T)) with a large enough absolute additive constant makes this at most a_T. Let P_E be orthogonal projection. The whole-line sixth estimate on f conjugate(P_Ev_j) gives

    ∫_(R) |⟨exp(2πitx)f,P_E v_j⟩|⁶dt ≤ A||f||∞⁶ ||P_Ev_j||⁶.

The sum of these right sides is ≤A||f||∞⁶ b³ dim E by the Bessel bound. At each t the squared ℓ² norm of the residual coefficients is ≤b a_T². The ℓ⁶ sixth power is therefore at most b³a_T⁶. Use |x+y|⁶≤32(|x|⁶+|y|⁶), integrate and divide by T for the first result. The second follows by Cauchy–Schwarz in j, then in t, since Σp_j≤b.

## Consequence for cubic monomial coupling

Let B be the genuine positive cubic escape operator of [PhysicalSixthDefectOperator.md](PhysicalSixthDefectOperator.md). Use an arbitrary fixed orthonormal basis and the normalized unordered cubic monomial basis induced by it. Write B_diag for the diagonal operator in that basis. The marked-coordinate link contraction of [this proof](https://github.com/tharunekam/math-work/commit/046c178147c2b3b4774dc29d1c0b9f1a90cd2c3d), with the constant-factor adjustment for repeated slots, gives B_diag((U_t f)^⊗3)≤C(Σp_j)(Σp_j²). Here an operator evaluated at a vector denotes its quadratic form. Its Cesàro mean thus satisfies the second bound above. Modulation invariance and the principal term give B((U_t f)^⊗3)=B(f^⊗3)>0 at every t. Markov's inequality now gives, on at least half of [0,T],

    B((U_t f)^⊗3)/B_diag((U_t f)^⊗3)
         ≥ c_f [T/(N_T(1+log(T/N_T)))]^(1/2).

Equivalently the normalized cubic Gram matrix B_IJ/sqrt(B_II B_JJ), restricted to the nonzero diagonals, has unbounded norm on finite compressions in *every* choice of one-particle basis. Indeed a uniform bound would imply B≤C B_diag on every finite linear combination and then by continuity on all pure orbit tensors. Zero diagonal entries have zero corresponding rows by positivity. For K with N_T≤CT^s and s<1 the lower grows at least as T^((1−s)/2)/sqrt(1+log T). The estimate applies to the singular geometric shell examples, with their own dimensions and box covers, as an obstruction to constructing an actual field over such a profile by bounded-multiplicity or bounded-degree cubic phase couplings.

