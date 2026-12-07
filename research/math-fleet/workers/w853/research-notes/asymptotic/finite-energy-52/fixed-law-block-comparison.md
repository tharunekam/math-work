# A fixed group-assignment law for varying band labels

Let D be the natural distance matrix, with permanent d>0. Partition the n columns into nonempty groups J_g of sizes k_g. Fix positive integer column weights w_j and a nonnegative reference array A⁰. Write B⁰_ig=Σ_{j∈J_g} A⁰_ij w_j, and assume B⁰_ig>0. Write Ω for assignments g(1),…,g(n) of rows to groups with the prescribed counts k_g. The reference law on Ω is proportional to ∏_i B⁰_{i,g(i)}. Its normalizer Z⁰ and row-group marginals μ_ig are the indicated coefficient of ∏_i Σ_g B⁰_ig y_g and B⁰_ig times its derivative divided by Z⁰.

Given a new array A, put M_ij=A_ij w_j, B_ig=Σ_{j∈J_g} M_ij>0, and P_ij=μ_ig M_ij/B_ig for j∈J_g. Define e_j=1−Σ_i P_ij, ℓ_ig=min_{j∈J_g}P_ij, and L_g=Σ_i ℓ_ig. Assume all L_g>0 and e_j≥−L_g. Then

    log(per A/d) ≥ log[ Z⁰ ∏g k_g! /(d ∏j w_j ∏g k_g^{k_g}) ]
                  + Σ_ig μ_ig log(B_ig/B⁰_ig) − Σ_g Σ_{j∈J_g} e_j²/L_g.

The same reference may serve any number of target matrices. This is the fixed-reference specialization of the worker's grouped-column capacity comparison.

## Proof

The column defects sum to zero inside each group because its expected occupancy is k_g. Thus R_ij=P_ij+ℓ_ig e_j/L_g is nonnegative, preserves every row-group sum μ_ig, and has unit column sums. It vanishes wherever P_ij vanishes. With the usual zero conventions, log x≤x−1 gives

    Σ_ij R_ij log(R_ij/P_ij) ≤ Σ_{P_ij>0} (R_ij−P_ij)²/P_ij
                              ≤ Σ_g Σ_{j∈J_g} e_j²/L_g.

For positive indeterminates x_j, put
Q(x)=[y^k]∏_i Σ_g y_g Σ_{j∈J_g} M_ij x_j.
To establish the block-capacity inequality, extract squarefree coefficients one block at a time in the original product. For any fixed choice of the positive variables outside the current block, substitute one common auxiliary scalar times those fixed values in each future block and extract each prescribed auxiliary degree by derivatives at zero. Extract previous squarefree coefficients by mixed derivatives at zero. The resulting polynomial in the current block is homogeneous of degree k_g and real stable by positive substitutions, differentiation and real specialization. Its squarefree coefficient bounds its capacity below by the factor k_g!/k_g^{k_g}. Iterating the inequalities with all future positive variables fixed gives per(M)≥(∏g k_g!/k_g^{k_g}) inf_{x>0} Q(x)/∏x_j. This is the established column-block theorem in arithmetic/column-block-capacity/README.md.

The variational inequality needed here can be proved directly for Q. Expand over balanced assignments and apply weighted AM–GM with weights given by the reference law. Inside each row-group apply weighted AM–GM with weights R_ij/μ_ig. The resulting product of powers of x has exponent one in every column. The entropy of the reference law equals log Z⁰−Σ μ_ig log B⁰_ig. The row logarithms and entropies combine to Σ μ_ig log B_ig−Σ R_ij log(R_ij/P_ij). This gives the stated lower bound for inf Q(x)/∏x_j after multiplying by ∏ k_g!/k_g^{k_g}. The coefficient of ∏x_j is per(M)=per(A)∏w_j. QED.

## Integer evaluation

The executable uses U=10⁷. The normalizer, derivatives, masses and reference block sums are computed by exact forward and adjoint coefficient recurrences. The first logarithm is rounded down with the canonical rational logarithm. Each μ is bounded by adjacent integer multiples of 1/U. For x=(B−B⁰)/B⁰, integration gives log(1+x)≥x−x²/[2(1+min(0,x))]. Apply it with an outward interval for x, choosing the weight endpoint according to the sign of the resulting lower logarithm. Round every minimum ℓ down, column mass in both directions, and squared defect cost up. The C++ evaluator introduces a second binary scale 2³² purely to reduce integer divisions. Its lower and upper scaled reciprocals are rounded separately before multiplication. A positive certificate requires the final integer lower bound b to satisfy 256 n² b > U Σ_d(f(d)−d)².
