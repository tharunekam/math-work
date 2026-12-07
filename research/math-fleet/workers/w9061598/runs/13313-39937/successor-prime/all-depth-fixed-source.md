# Fixed-source dyadic bounds hold at every descendant depth

Suppose q₀ divides a positive odd integer N. Inductively, let an odd qᵢ₊₁≥3 divide qᵢ+1 with integer quotient dᵢ≥2. The upper bounds 438,490,1523 from rank-five-thirty-nine.md apply to v₂(qᵢ+1) at **every depth** when N=A,B,C respectively. The path may branch if different choices of divisor are available. No primality, squarefreeness, or global unitary-perfect assumption is necessary for the numerical statement.

For any term t on the path, there are integers h>k≥0 with N+k=ht. Initially h=N/q₀ and k=0. If q+1=dt, replace (h,k) by (hd,k+h); the new offset is less than 2h≤hd and N+k+h=h(q+1)=hdt. At the terminal t set z=h+k. Then N+z=h(t+1) and

    2N−z(t−1)=(h−k)(t+1)>0.

If M=2^m divides t+1, its complementary residue u=M−(N mod M) is at most z, and M−2≤t−1. Therefore u(M−2)<2N. The same three exact inequalities previously computed contradict that necessary condition at m=439,491,1524. This extends the earlier two-step argument without searching or factoring the actual descendants.

A finite control independently checked the interval, its propagation, and the strict product inequality on every odd divisor and every recursively decreasing odd successor for all odd N from 3 to 1501. It tested 2572 roots, 18258 path states and depth up to 9. The Lean source proves the symbolic interval and obstruction, and instantiates all three closed bounds using ordinary kernel decision procedures. Its compilation receipt is pending.
