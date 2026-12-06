# Raw second moment under an arbitrary band permutation

At orders 70–79 let a_i=n u_i(0), T_ij=a_i a_j f(|i−j|)/n², E=T−S₀, and V=diag(1+y_i) the true scale ratios, so S=VTV. Put q=Σδ_d²/n², δ_d=f(d)−d, and P_d=Σ_{h≤d}δ_h. J denotes the constant matrix with entries 1/n. This estimate concerns the squared Frobenius norm of J−S.

## Discrete transport before stochastic rescaling

Put b_d=Σ_i a_i a_{i+d} and c_d=Σ_i a_i²a_{i+d}², omitting out-of-range pairs. For P'_d=Σ_{h≤d}(f(h)²−h²) one has P'_d≥(d+2)P_d. Remove shared values between {1,…,d} and its image, match the remaining images H>d with low labels 1≤l≤d, and use H²−l²=(H−l)(H+l)≥(d+2)(H−l). The verified discrete scale intervals give c_d−c_{d+1}>0 and

    (d+2)(c_d−c_{d+1})/n − 2(b_d−b_{d+1}) ≥−3.42.

Expand tr((J−T)²)−tr((J−S₀)²) as the two sums 2Σc_d(f(d)²−d²)/n⁴−4Σb_dδ_d/n³. Abel summation, nonnegativity of P and ΣP_d=n²q/2 give the lower bound −3.42q/n. The code also admits a smaller range for |δ_d|; it uses the unrestricted choice in the declared comparison.

## Movement under diagonal scaling

Let D_ij=T_ij(T_ij−1/n), and let c_i be its row sum. Writing v_i v_j−1=y_i+y_j+y_i y_j and retaining the nonnegative squared difference gives

    ‖J−S‖²_F ≥ ‖J−T‖²_F + 4Σ y_i c_i + 2yᵀDy.

At the natural matrix n c_i is the ith squared centered row norm. Its mean is σ=tr(B₀²), and its standard deviation is at most .08. For s≥‖y‖² and Σ y_i≥−s₋q, the natural part of Σ y_i c_i is at least −σs₋q/n−.08√(s/n). The change in the row-sum vector has two parts, given by row sums of (2S₀−J)∘E and of E∘E. For the former put C_{id}=Σ_{|j−i|=d}a_i a_j(2d a_i a_j/n−1). Then this vector is n⁻³Σ_d P_d(C_d−C_{d+1}); its Euclidean Gram has diagonal ≤109 and off-diagonal upper bound 106. By the usual prefix bound its norm is at most n⁻¹√(109[.221q(q/n)^(2/3)+q/(6n²)]+106q²/4). The latter part has norm at most (​max_i Σ_j E_ij²)^(1/2)‖E‖_F ≤2m²√(A₄/n)q/n. Multiply their sum by √s to bound the additional dot product.

For the last term use n Σ_j(T_ij−1/n)²≤H=.48 and row masses ΣT_ij≤r_max on this displacement interval. Thus n Σ_j T_ij²≤H+2r_max−1 and the absolute row sum of D is at most √(H(H+2r_max−1))/n by Cauchy. Combining these inequalities gives the extra candidate for tr((J−S)²) used in every positive paired Newton coefficient. All bounds for the raw lags and the marked Gram are rational dot products using the same two-sided natural scale interval.
