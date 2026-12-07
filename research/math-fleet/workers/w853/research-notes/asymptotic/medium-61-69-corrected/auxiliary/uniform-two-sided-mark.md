# Uniform two-sided natural marked estimate

Let aᵢ=n uᵢ be the natural symmetric scaling coordinates of the distance path, S₀ its stochastic scaled matrix and X=J−S₀≥0, where Jᵢⱼ=1/n. Assume max aᵢ≤M and n max|aᵢ₊₁−aᵢ|≤D. With a band permutation f, let Eᵢⱼ=aᵢaⱼ(f(|i−j|)−|i−j|)/n² and q=n⁻²∑(f(d)−d)². Set K=2MD and C=D²+K²+2M²K. Then
\[
 \|X^{1/2}EX^{1/2}\|_{op}
 \le {q\over n}\{M^2+M\sqrt{2M^4+D^2/n+C}\}.
\]
This is an operator bound for the original signed perturbation. The constants depend on the chosen bounds for the natural path scales.

Put zᵢ=aᵢX½eᵢ, bᵢ=aᵢ² and Gᵢⱼ=〈zᵢ,zⱼ〉. The natural matrix gives Gᵢⱼ=aᵢaⱼ/n−bᵢbⱼ|i−j|/n², hence |Gᵢⱼ|≤M²/n by positive semidefiniteness and the diagonal values. Write Δzᵢ=zᵢ₊₁−zᵢ. On the same edge
\[
 \|\Delta z_i\|^2=(\Delta a_i)^2/n+2b_i b_{i+1}/n^2
 \le D^2/n^3+2M^4/n^2.
\]
For i<j, every pair of sites in the adjacent-edge rectangle preserves the order, including the coincident site for j=i+1. On that rectangle the absolute distance is affine. Its mixed difference is
\[
 \Delta_i\Delta_j[b_i b_j(j-i)]
  =(j-i)\Delta b_i\Delta b_j+b_j\Delta b_i-b_i\Delta b_j.
\]
Use |Δbᵢ|≤K/n to get |〈Δzᵢ,Δzⱼ〉|≤C/n³ for distinct edges.

Let T_d have entries aᵢaⱼ on |i−j|=d and zero elsewhere. An ordered summand whose sum with its transpose equals X½(T_d−T_{d+1})X½ is the sum over i≤n−d−1 of zᵢ(zᵢ₊d−zᵢ₊d₊₁)ᵀ, plus zₙ₋d zₙᵀ, using indices 1,…,n. The last term has Frobenius norm at most M²/n. The squared Frobenius norm of the first sum is the sum of Gᵢⱼ〈Δzᵢ₊d,Δzⱼ₊d〉 over all pairs of allowed indices. Separating equal and distinct indices and using the preceding bounds gives at most (M²/n²)(2M⁴+D²/n+C). Add the transpose for the complete band difference. Finally the prefix sums P_d=∑_{j≤d}(f(j)−j) are nonnegative, with ∑P_d=n²q/2 and P_{n−1}=0. The identity E=n⁻²∑P_d(T_d−T_{d+1}) proves the estimate.

The finite signed-moments checker in the earlier transfer computes the individual squared Frobenius values more tightly at n=51,…,69. This calculation gives the uniform q/n order under the stated scale assumptions.
