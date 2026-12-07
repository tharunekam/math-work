# The second term of the exact logarithmic square root

Use natural logarithms, and put a=1/√(π log 2). For g_n=log₂(n+2) let w be its unique nonnegative antitone convolution square root. With p_n=a√((1+log(n+1))/(n+1)), the respective coefficient estimates are

    w_n = a√(log n/n)[1 + (log 2)/log n + O(1/log² n)],
    p_n = a√(log n/n)[1 +      1/(2 log n) + O(1/log² n)].

Consequently w_n−p_n ~ a(log 2−1/2)/√(n log n)>0 eventually, and Σ_{j≤N}(w_j−p_j) ~ 2a(log 2−1/2)√(N/log N). A single binary set cannot have bounded prefix discrepancy for both weights. The [rounding transfer](fractional-rounding-transfer.md) shows how to change the set while preserving r(n) to o(log n).

## Coefficient calculation

Let h=1−z, L=log(1/h), t=−log z and G(z)=Σ g_n z^n. Then G(z)=−z^−2 ∂_s Li_s(z)|_{s=0}/log 2. The convergent polylogarithm expansion at z=e^−t, differentiated near s=0, gives

    −∂_s Li_s(e^−t)|₀ = t^−1(log(1/t)−γ)−ζ′(0)+O(t).

Here γ is Euler's constant. Since t=h+O(h²), taking the square root positive on (0,1) yields, in a dented complex neighborhood of 1,

    W(z)=(log 2)^−1/2 h^−1/2 [L^1/2 − (γ/2)L^−1/2 + O(L^−3/2)].

For the continuation set d_n=g_n−g_{n−1}, with g_{−1}=0, and Γ(z)=Σ_{n≥1}(d_{n−1}−d_n)z^n. Its nonnegative coefficients sum to 1 and are strictly positive at 1 and 2. Thus |Γ(z)|<1 on the closed unit disk away from z=1. In view of h²G(z)=1−Γ(z), G has no zero there. The polylogarithm continuation, compactness away from 1, and the local expansion near 1 give a thin dented disk on which the branch W=√G is analytic. The apparent singularity at z=0 is removable for G, with G(0)=1.

Apply logarithmic singularity transfer with α=1/2. The coefficient of h^−α(L/z)^β is n^(α−1)(log n)^β/Γ(α) times [1−βψ(α)/log n+O(1/log² n)]. Replacing L by L/z in the local expansion only introduces lower-order terms. Transfer of the analytic remainder has order O(n^−1/2(log n)^−3/2). The second relative coefficient is −(γ+ψ(1/2))/2=log 2. The asserted p expansion is the Taylor expansion of its explicit definition. The prefix equivalent follows by summation of the positive comparison sequence 1/√(n log n), for example by comparison with its integral.

References: [DLMF 25.12.12, polylogarithm expansion](https://dlmf.nist.gov/25.12.E12), [DLMF 5.4.13, digamma at one half](https://dlmf.nist.gov/5.4.E13), and [Flajolet and Sedgewick, Analytic Combinatorics, Theorems VI.2 and VI.3](https://algo.inria.fr/flajolet/Publications/book.pdf). The new application here is the comparison of the two specific rounding requirements for the registered Erdős problem.
