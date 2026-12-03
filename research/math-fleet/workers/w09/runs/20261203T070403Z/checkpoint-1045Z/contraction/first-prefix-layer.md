# Positivity on the first nontrivial adjacent-derivative prefix layer

Let n≥4, r=2n−2, 0≤k≤n−3, q=n−k−2, a=x_k and b=x_{k+1}. Use the full order x_i=y_0+⋯+y_i and the normalized polynomial F from MO 121687. The prefix degree of any monomial is its total degree in y_0,…,y_{k+1}.

**Theorem.** Every coefficient of Q=(∂_bF−∂_aF)/(b−a) of prefix degree at most B=r+2k(k+2) is nonnegative.

For prefix degree <B this is the prior support argument. The new case is equality, where the negative block genuinely contributes.

From the exact factored quotient, all blocks other than the following two have nonnegative coefficients:

- the power-sum contribution L=r h_{n−2}(a,b)(T/n)^{r−1}, T=Σ_i x_i^n;
- the subtracted contribution Z=2n 2^{−n} P² h_r(a,b) H((ab)²).

Here h_s=Σ_{j=0}^s a^j b^{s−j}, P=∏_{i≠k,k+1}x_i, and H(t²)=∏_{i≠k,k+1}(x_i^r+t²(P/x_i)²).

Each of the k lower factors in H must use its complementary term to attain prefix degree B, since the alternative has degree r strictly greater than 2k+2. Each upper factor must use its pure power, since its alternative has positive prefix degree. Put U_j=x_{k+1+j}−b for j=1,…,q. The exact prefix component is therefore

    Z_B=2n 2^(−n) h_r(a,b) (ab)^(2k) (∏_{i<k} x_i^(2k)) (∏_{j=1}^q U_j^M),    M=2(n+k).

Writing ≤ for coefficientwise order after the indicated full substitution, all prefix variables x_i with i≤k+1 satisfy x_i≤b. Thus the prefix factor preceding the U product is bounded by 2n(2n−1)2^(−n)b^B.

Keep only upper input summands in T and use h_{n−2}≥b^{n−2}. Define N=n(r−1), d=B−(n−2)=n+2k(k+2). Then N−d=qM. The resulting prefix-degree-B part of L dominates

    r n^(1−r) b^B P_d(U),   P_d(U)=[v^d] (Σ_j (v+U_j)^n)^(r−1).

This is a symmetric homogeneous nonnegative polynomial in U_1,…,U_q of degree qM. After the cumulative substitution in the U variables, every normalized symmetric monomial mean of degree qM dominates ∏U_j^M coefficientwise. This is the ordered-variable form of Muirhead. For completeness a balancing step from exponents A,B with A≥B+2 subtracts a symmetric pair of monomials with exponents A−1,B+1. The paired difference at entries s≤t is

    (st)^B (t−s)(t^(A−B−1)−s^(A−B−1)),

which has nonnegative gap coefficients. Repeated balancing reaches the balanced vector (M,…,M). Applying the comparison to each orbit in P_d gives

    P_d(U) ≥ q^(r−1) binom(N,d) ∏U_j^M.

It remains to bound (q/n)^(r−1) binom(N,d) from below by 1. If d≥r−1, also N−d=qM≥r−1, so binomial unimodality and binom(N,r−1)≥(N/(r−1))^(r−1) give the claim. The last bound follows by comparing each factor (N−i)/(r−1−i) with N/(r−1). If d<r−1 then n>2k(k+2)+3 and q≥n/2, using n≥4 for k=0. Since d≥n, binom(N,d)≥(N/d)^d≥n^n. This is at least 2^(r−1) for n≥4. Finally r≥2n(2n−1)2^(−n) for n≥4, since 2^n≥2n+2 and (2n+2)(2n−2)≥2n(2n−1). These bounds imply L_B≥Z_B as claimed.

The endpoint k=n−2 has no upper inputs and is excluded. The argument gives no proof of the sign at arbitrary higher prefix degree or of the full conjecture.
