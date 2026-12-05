# Matching upper and lower entropy of actual principal levels with early collisions

Let A=C_3=[[3,1],[1,0]], u=(3+√13)/2, L_j=tr(A^{2j}), and H→∞ with H=o(j). Among integers L_j≤n<4L_j, let E(j,H) count levels at which distinct integral radius-(8j+H) ball vertices collide in the registered full signed SL₂ group. Define the corresponding projective count in the same way. For **each** of these two actual counts,

    log E(j,H) = Θ( H log(j/H) ).

The upper bound follows from the marked-letter estimate 06c13196c28a7ca756e63f8680d3df13bcc87d01: a principal spelling of length ≤16j+2H has O(H+1) exceptional letters in this fixed annulus, and every complementary stretch has one of eight phases. Choosing positions costs exp(O((H+1)(1+log(j/(H+1)))+log j)). The hyperbolic trace fixes ±kn²±2 with 1≤k≤exp(O(H+1)). This remaining factor is absorbed. When H→∞ and H=o(j), log j is O(H log(j/H)). See f6944aad7b1fae5d65a9747317b9aa7c78561f7d for the arbitrary-annulus version.

## Palindromic prefixes eliminate almost all multiplicity

Choose k=⌊j/3⌋. For each length-k word P in the two positive symmetric digits A,C_2 with exactly t occurrences of C_2, put M=P Pᵀ. The integer matrix M is a positive continuant palindrome with determinant one. Different ordered P give different M because the first k digits of the palindrome recover P by freeness of the positive run monoid. The total digit cost of M is 8k−2t.

Let v be the unit positive eigenvector of A proportional to (u,1), and write θ=vᵀMv. For any nonnegative vector x, vᵀAx=u vᵀx and vᵀC_2x≥(u−1)vᵀx, since C_2=A−diag(1,0). The upper operator norm of either digit is at most u. Thus

    u^{2k}(1−1/u)^{2t} ≤ θ ≤ u^{2k}.

Write ψ≥0 for the trace on the other orthogonal eigenline; ψ≤u^{2k}. Choose N minimal with n=tr(A^N M)≥L_j. As above the recurrence gives n<4L_j. At an even N the trace u^N θ+u^(−N)ψ is at least u^N θ. Taking the first even exponent with u^N θ≥L_j gives

    N ≤ 2j − log_u θ + 3 ≤ 2j−2k + 2t log_u(u/(u−1)) + 3.

Conversely tr(A^N M)≤2u^{N+2k}, so N≥2j−2k−O(1). Thus only O(t+1) choices of N arise. The cost of W=A^N M satisfies

    4N+8k−2t ≤ 8j+12+κt,
    κ = 8 log_u(u/(u−1)) − 2 = 0.41485… .

Taking t=⌊(H−12)/κ⌋ gives t=Θ(H) and t<k for large j. The actual signed and projective principal scalar-square construction b9b98d6e4b9074fbb7701bb6cef156dc4fcc4c1d then gives a collision at every constructed n up to the promised radius.

For fixed N,n the coprimality argument of aba3c1a1b7cf3422e073caae10464bf08c6f1436 shows T=tr M and U=tr(AM) are fixed. Indeed the coefficient F_N^* of A in A^N is of order u^N, and the preceding lower bound N≥2j−2k−O(1) ensures F_N^*>4u^{2k} since k=⌊j/3⌋. This is greater than every possible difference of T's. The symmetric matrix entries M=[[a,b],[b,T−a]] then satisfy 3a+2b=U and a(T−a)−b²=1. Substitution gives a nonzero quadratic equation in a, of quadratic coefficient −13, hence at most two such M. Consequently

    E(j,H) ≥ binom(k,t)/(C(t+1)).

Using binom(k,t)≥(k/t)^t gives the lower estimate, for both physical groups simultaneously. No assumed multiplicity bound for class numbers or word traces is needed in this palindromic subfamily. The related unrestricted prefixes in aba3c1a1b7cf3422e073caae10464bf08c6f1436 also include an elementary norm-Euclidean proof and 33,537 direct scalar-square verifications in a0356ab0a1217e90517c5655f1c327c60d5dde89 and 0a0941c899f138f8cb393327cf147c08676f7f7e. The two-sided estimate is an asymptotic theorem about how many moduli have any original early collision. It does not decide their global sphere shapes.
