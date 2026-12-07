# Adjacent-band derivative of the centered determinant at the natural path

Let D_ij=|i−j|, U=diag(u), S=UDU be the symmetric stochastic scaling, J_ij=1/n, and B=J−S. For a small perturbation of the band weights d to d+t δ_d, rescale symmetrically to stay stochastic and let F=det(I−B²)^(-1/2). Under the uniform natural bounds n max(u)≤M and ‖B‖₂≤ρ<1, the first derivative of log F is Σ_d γ_d δ_d with a uniform estimate

    max_(1≤d<n−1) |γ_d−γ_(d+1)| ≤ C(M,ρ)/n³.

In particular for δ_d=f(d)−d where f permutes the positive bands and L=Σδ_d², the absolute linear term is at most C(M,ρ)L/(2n³). The hypotheses hold for all sufficiently large natural orders by the finite-scaling and spectral argument in natural-path-continuum/natural-path-limit.md. This derivative estimate does not bound higher-order terms for perturbed matrices.

## Differentiation at the stochastic scaling

Write D' for the raw direction, E=UD'U, and h for the first derivative of log u(t). Differentiating the row sums gives (I+S)h=−E1. The matrix I+S has a positive spectral lower bound 1−ρ since S=J−B, so the local scale derivatives exist by the implicit function theorem. The scaled derivative is E+diag(h)S+S diag(h). Put R=B(I−B²)^(-1) and b=(I+S)^(-1)2 diag(RS), writing diag(RS) here for the diagonal vector. Differentiating the log determinant gives minus the trace of R times that scaled derivative. Symmetry eliminates h, giving the exact signed gradient

    γ_d = Σ_(i<n−d) u_i u_(i+d) [b_i+b_(i+d)−2R_(i,i+d)]

in zero-based site indexing.

## Entrywise changes from one site to the next

The relation 1/u_i=Σ_j |i−j|u_j gives |u_(i+1)−u_i|≤M³/n². Every entry of S is bounded by M²/n and its first difference in either site by (M²+M⁴)/n². The corresponding bounds hold for B with changed constants. Thus a single row of B has Euclidean norm O(n^(−1/2)) and the difference of consecutive rows has norm O(n^(−3/2)). All implicit constants in this note depend only on M and ρ.

Write R=B+B [B(I−B²)^(-1)] B. The middle factor in brackets has bounded operator norm. The row and column Euclidean estimates then give |R_ij|=O(1/n) and either one-site difference O(1/n²). For y_i=2Σ_j S_ij R_ij we likewise obtain |y_i|=O(1/n) and consecutive differences O(1/n²), using the entrywise change of S, the change of R and Σ_j S_ij=1. Now ‖b‖₂=O(n^(−1/2)) by the inverse spectral bound. The equation b=y−Sb, the row norm of S and the row-difference norm of S imply |b_i|=O(1/n) and |b_(i+1)−b_i|=O(1/n²).

In the formula for γ_d each summand is O(n^(−3)). For each of the retained sites its change as d increases by one is O(n^(−4)), using both the scale difference and the R,b differences. The missing endpoint contributes O(n^(−3)). Summing the retained terms proves the adjacent-band estimate.

For a permutation the prefix sums P_j=Σ_(d≤j)(f(d)−d) are nonnegative since distinct positive integers have the least possible initial sum in natural order. Their total is −Σ d(f(d)−d)=L/2 by equality of the sums of squares of the two lists. Summation by parts proves the asserted permutation bound without replacing the perturbation by its absolute sum.

The accompanying independent numerical check uses both inverses I±B and the full linear response of the scaling. It checks the largest absolute adjacent derivative against a centered finite difference through order 128. These floating-point comparisons are diagnostics for the sign and normalization of the analytic formula.
