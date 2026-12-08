# The cofactor of every prime-power component must grow

Suppose an entire cyclotomic value satisfies Φ_d(3)=k⁴+1 with k positive, and write d=mqᵃ, where q is prime, a≥1, and q∤m. The earlier local sieve gives 8|d and a positive even number of distinct odd prime factors of d. The earlier radical cutoff gives d/rad(d)<φ(rad(d)). For every odd q define U=2m·16^{φ(m)}. Then
     
    q ≤ 1+2(8U+2)(bitlength(U)+2),     d < m²q².

This covers every exponent of the deleted prime. In particular each fixed m admits only finitely many candidates d, all effectively enumerable. Uniformly along a hypothetical sequence of whole-value solutions with d→∞, every such residual cofactor satisfies m≫log d; more precisely for odd q,
     
    log d ≤ 2(log 16)φ(m)+O(log(2m)).

To prove this, put r=rad(m), v=m/r and f=Φ_r. Since q is odd, 8|m and 2|v. The first negative-Pell scale in `all-multiplicities.md` applies unchanged for arbitrary such m. For n=(q−1)/2 it gives
     
    (3ⁿ)²−D y²=−1,     D | rad(2v f(3ᵛ) f′(3ᵛ)).

The derivation uses only 2|v, coprimality with q and the original quotient identity. The reduction to the fundamental negative unit uses D≡10 (mod 24) and the odd-power recurrence from the same note. Thus n≤(8D+2)(bitlength(D)+2). Write t=φ(r). The roots of f have modulus one, so |f(X)|≤(X+1)^t and |f′(X)|≤t(X+1)^{t−1} for X≥1. The factors at 3ᵛ are positive and 3ᵛ+1≤4ᵛ. Consequently 2v f(3ᵛ) f′(3ᵛ)≤2vt·16^{vt}≤U since vt=φ(m)≤m. This gives the explicit bound for q. The radical cutoff also says vq^{a−1}<φ(r)(q−1)≤rq, yielding d<m²q². Taking logarithms gives the displayed quantitative bound, using log(bitlength(U)+2)=O(log(2m)). For q=2 directly use d<rad(d)²≤4m².

For a second consequence, order the exact prime-power components of d by size and call the second largest u. Delete the largest component. All components of the residual m are ≤u and pairwise coprime, so m divides lcm(1,…,⌊u⌋). Therefore ψ(u)≥log m≥log log d−O(1), for ψ the second Chebyshev function. The prime number theorem gives u≥(1−o(1))log log d. This is a necessary condition on the full cyclotomic-value construction. It does not resolve the base-3 pseudoprime existence theorem for unrestricted k.
