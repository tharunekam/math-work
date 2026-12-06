# Integer certificates for a permanent lower bound from column blocks

For a nonnegative n×n matrix A, partition its columns into blocks g of sizes k_g. Choose positive integer column weights w_j. The following certificate gives a lower bound on the permanent using a dynamic program with one count coordinate for each block except the largest. With four blocks of comparable sizes, the table has O(n³) entries per row. The argument applies to arbitrary matrices and block sizes with the stated support condition.

Let M_ij=A_ij w_j, b_ig=Σ_{j∈g} M_ij. Write Z for the coefficient of ∏_g y_g^{k_g} in ∏_i(Σ_g b_ig y_g), and F_ig=∂Z/∂b_ig. The count DP and its reverse compute Z and all F exactly. Let

    C_ij=M_ij F_ig,    E_j=Z−Σ_i C_ij,
    l_ig=min_{j∈g} C_ij,    L_g=Σ_i l_ig.

Each row of C has sum Z. The sum of E within each block is zero. If E_j≥−L_g for every j in g, define δ=Σ_g Σ_{j∈g}E_j²/(ZL_g). A block with L_g=0 is allowed when all its E_j are zero and contributes no penalty. Then

    per A ≥ (∏_g k_g!/k_g^{k_g}) (Z/∏_j w_j) exp(−δ).

The verifier uses exp(−δ)≥1−δ. It additionally multiplies its result by 1−q/256 to certify the stronger logarithmic comparison at the stated squared displacement q, and rejects a nonpositive factor.

## Proof

For p(x)=∏_i(Σ_j A_ij x_j), retain just those terms whose degree in each block is k_g, obtaining T(x). The stable homogeneous capacity bound gives per A≥(∏_g k_g!/k_g^{k_g}) inf_{x>0} T(x)/∏x_j. To see this without assuming that T is jointly stable, extract the squarefree coefficient block by block. At the step for one block, project all still-fixed positive blocks to their prescribed degrees by substituting x_j=t_g y_j there. Differentiate in each t_g and specialize to zero. The resulting homogeneous section is real stable in the free block, so its squarefree coefficient is at least k_g!/k_g^{k_g} times its capacity. Previously extracted squarefree coefficients in the original polynomial are mixed derivatives at zero and preserve stability. Iterating supplies the infimum over all blocks. See the preceding centrosymmetric-block-permanent.md proof for the two-block case and the capacity inequality used.

At x=w, normalized terms in T give the following random assignment. First choose the block g_i in each row with the prescribed global totals, giving a block configuration probability proportional to ∏ b_{i,g_i}. Conditional on this assignment, independently select a column in the assigned block with probabilities M_ij/b_ig. The row-column marginals are C_ij/Z. If l_ig>0, add l_ig E_j/L_g to C_ij in its block, and leave zero-repair rows or blocks unchanged. The resulting C' is nonnegative and supported on C, with unchanged row-block sums and column sums exactly Z. Retain the same law of block assignments and use C'_ij/Σ_{j∈g}C_ij for the conditional selection instead. A zero marginal block event never needs a conditional law. Denote the original and repaired assignment laws by Q and Q'. The relative entropy chain rule and log t≤t−1 bound their divergence by

    KL(Q'||Q) ≤ Σ_{ij:C_ij>0} (C'_ij−C_ij)²/(Z C_ij) ≤ δ.

The last inequality uses C_ij≥l_ig and Σ_i l_ig=L_g. For any positive x, the Gibbs variational inequality applied to Q' lower bounds log(T(x)/∏x_j) by log(Z/∏w_j)−KL(Q'||Q): the linear term in log(x_j/w_j) vanishes because every column has expectation one under Q'. This proves the claimed capacity and permanent lower bound.

## Checks

The verifier checks every row and block marginal, signed repair feasibility, the directed entropy penalty, and the final comparison with exact integers. Floating point is used only to suggest positive integer weights; every choice is valid once supplied to the verifier. The independent small-order test computes full permanents by subset DP for 161 examples through order ten. A separate order-61 instance swaps the first and seventh positive distances. Its integer certificate lower bounds per A/(per D·exp(q/256)) by 1.023128938. Broader families are tracked separately. The full original A085807 theorem remains open.
