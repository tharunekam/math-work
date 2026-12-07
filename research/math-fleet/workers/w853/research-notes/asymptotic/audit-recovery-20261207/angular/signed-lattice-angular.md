# Finite lattice proof of the signed angular permanent tail

Let J be the n by n matrix with entries 1/n. Let B be real symmetric with B1=0. For 0≤k≤n assume the centered elementary-symmetric inequality
\[
  |e_k(z)|^2 \le C_{n,k}{n\choose k}(\|z\|_2^2/n)^k
  \qquad (z\in\mathbb C^n,\ \sum_i z_i=0).
\]
Write λ₁,…,λᵣ for the nonzero eigenvalues of B and hₖ for the complete homogeneous symmetric polynomial. The absolute degree-k coefficient of per(J−tB)/(n!/nⁿ) is at most Cₙ,ₖ hₖ(|λ₁|,…,|λᵣ|). A discrete proof uses phase orthogonality, finite compositions and comparison of leading coefficients of ordinary real polynomials. The cases k=0 and B=0 follow directly.

Choose real orthonormal eigencolumns and write B=LRᵀ with L=U diag(√|λⱼ|) and R=U diag(sign(λⱼ)√|λⱼ|). Both maps take values in the centered subspace. Both have exactly the same squared column-coordinate norm ∑ⱼ|λⱼ||ξⱼ|². Put P(ξ)=eₖ(Lξ), Q(ξ)=eₖ(Rξ) and denote their homogeneous coefficients by pₐ,qₐ for multi-indices |a|=k. Then
\[
  D=\sum_{|I|=|K|=k}\operatorname{per}B_{I,K}
     =\sum_{|a|=k}a!\,p_a\overline{q_a},\qquad a!=\prod_j a_j!.
\]
Indeed the terms in the two products of k linear forms correspond to assignments of a coordinate j at each chosen site. For given multiplicities a, exactly a! bijections between the two sets match all assigned coordinates. This counts each permanent term after expanding each B entry. Choosing the k nonconstant positions in the full permanent leaves (n−k)! constant matchings, so the normalized degree coefficient is (−1)ᵏ nᵏD/(n)ₖ.

For M a nonnegative integer, range over all m=(m₁,…,mᵣ)≥0 with ∑m=M, independently choosing each ωⱼ uniformly among the (k+1)-st roots of unity. Set ξⱼ=√mⱼ ωⱼ. Phase averaging the product P(ξ)overline{Q(ξ)} leaves exactly ∑ pₐ overline{qₐ}mᵃ. The angular bound applied to the two centered images, followed by the geometric-mean bound on their product, yields
\[
  \left|\sum_{a}p_a\overline{q_a}\sum_{|m|=M}m^a\right|
  \le C_{n,k}{n\choose k}n^{-k}
        \sum_{|m|=M}\left(\sum_j |\lambda_j|m_j\right)^k .
\]
Every sum here is a polynomial in M for nonnegative integers M. To find the degree and leading coefficient, the falling binomial basis gives
\[
  \sum_{|m|=M}\prod_j{m_j\choose a_j}
   ={M+r-1\choose k+r-1}.
\]
The identity counts weak compositions using the one-variable generating series z^{a_j}/(1−z)^{a_j+1}, equivalently repeated Vandermonde convolution. Since mʳ=r! binom(m,r) plus a polynomial of degree <r, the coefficient of M^{k+r−1} in ∑mᵃ is a!/(k+r−1)!. For the rightmost polynomial this coefficient is k! hₖ(|λ|)/(k+r−1)! by the multinomial theorem. Comparing leading coefficients in the two inequalities with opposite signs now gives
\[
 |D|\le C_{n,k}{n\choose k}n^{-k} k! h_k(|\lambda|).
\]
Here the left polynomial has real coefficients, since L,R were taken real. Multiplication by the normalized falling-factorial prefactor proves the claimed inequality exactly.

For the tail recurrence use ∑ₖhₖzᵏ=∏ⱼ(1−|λⱼ|z)⁻¹ and k hₖ=∑_{j=1}^k pⱼhₖ₋ⱼ with pⱼ=∑|λ|ʲ. For an operator cap η, a squared Frobenius cap f, and a nuclear trace cap t on this same B, p₁≤t and pⱼ≤fη^{j−2} for j≥2. When one eigenvalue has magnitude at least ℓ and every remaining magnitude is bounded by ξ, the further bound pⱼ≤ηʲ+(f−ℓ²)ξ^{j−2} holds for all j≥2. These are exactly the one-spectrum inputs needed for the high-degree recurrence. The numerical angular estimates and their input assumptions must still be established separately for the relevant n,k.

The accompanying exact check uses the centered signed kernel uuᵀ−vvᵀ with u=(1,−1,0) and v=(1,1,−2). The two nonzero eigenvalues are 2 and −6. It compares all degree-k minor permanents, Fischer coefficients and finite lattice leading differences, including the nonzero negative third-degree contraction.
