# Identifying the rank-four polynomial in recurrence (41)

Wästlund's integral conjecture is not proved here. We connect the exact division-free recurrence in [upstream reduction R1](https://github.com/lefttosolve2/open-math-agents/pull/172896) to the polynomial in [KSL/Machina Mathematica, v2](https://ideosphere.ai/papers/wastlund-zerofree-v2.pdf), Definition 2.3 and Theorem 4.1. The latter authors reported their formal zeros result for the explicit polynomial but excluded the symbolic derivation of its coefficient tables from their Lean verification; see §11. Their 235-pair step uses compiled evaluation. We do not reuse their program, claim their polynomial theorem as new, or assume the external verification meets the upstream axiom policy.

Write
$$q_s(m,n,z)=\prod_{a+b<s}\big((m-a)(n-b)-(s-a-b)z\big),\quad d_s=q_s(m,n,0),$$
where a,b are nonnegative integers. Let $f=(m)_4(n)_4=d_4/d_3$, with subscript denoting the falling factorial. The polynomial in cleared coordinates is
$$N=fq_3+g_2z^2+g_3z^3+g_4z^4+22 f z^5.$$
The integer coefficient tables for $g_2,g_3,g_4$ are precisely (3)–(5) in the cited article. Its normalized numerator is $N/d_4$.

For an array satisfying the fourteen R1 linear equations and $L_{00}=1$, **$q_4 L_{44}=N$ for every $m,n\ge4$ and every complex $z$**, including values at which the division-free equations happen to admit an array while a denominator vanishes. In particular no division by a $z$-dependent factor is necessary. To see this, list the cells $(i,j)$ in increasing row-major order, $i=1,\ldots,4$, $0\le j\le i$. Each equation has the form $a_v L_v=\sum_{w<v}b_{vw}L_w$. Write $U_v=\prod_{u\le v}a_u$ and $P_{00}=1$. Then
$$P_v=\sum_{w<v} b_{vw}\left(\prod_{w<u<v}a_u\right)P_w$$
satisfies $U_v L_v=P_v$ by induction. Put $H=(n-3)(n-2)(n-1)n$. The terminal coefficient $U_{44}=Hq_4$ by the change of indices $a=j,b=4-i$. Direct polynomial evaluation in the integral domain $\mathbb Z[m,n,z]$ gives $P_{44}=HN$; all 273 coefficients of $N$ agree after cancellation, without evaluating at any point. Since $H\ne0$ when $n\ge4$, the identity follows.

The accompanying script recomputes the whole bounded-size symbolic identity in two directions. A backward pass computes exact polynomial multipliers for all fourteen original equations and returns the same terminal constant. The coefficient comparison is exact. Scope: this proves an algebraic interface as ordinary mathematics. The matching integral still needs its actual recurrence (R1's H1); the deduction from the published k=4 zero-free statement to R1's H2 needs a kernel-acceptable instance of that polynomial statement. Nothing here settles k≥5 or establishes the registered conjecture.
