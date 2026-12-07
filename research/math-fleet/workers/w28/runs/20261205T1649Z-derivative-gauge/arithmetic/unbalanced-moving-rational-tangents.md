# Moving rational tangent directions for unbalanced marked prime pairs

Fix a real interior x under the usual bounded upper-density hypothesis. Use two prime divisors r<p of a positive squarefree m, B=m/(rp), q=1+xT_B, u=r−q>0, v=p−q−q(q−1)/u>0 and Δ=uv. Let j≥0 be a fixed moment order. For each sufficiently large q choose any collection of reduced rational directions h/l≥1, with h,l positive coprime integers. The directions may vary from one core to the next. No upper bound on h or l, and no comparability of r and p, is required. Count pairs with Δ≥K≥1 that meet at least one assigned direction's conditions

    v≤1/l,             |h u−l(p−q)|≤C(hl)^(1/4) sqrt(q).                (1)

For one core their total V_j(m) is bounded by a constant depending only on x,C,j times

    V_j(B) Σ_(assigned h/l) [ 1/K + 1/sqrt(hlK) ].                     (2)

The estimate holds for every subset, in particular with a terminal horizon. Repeated coverage only enlarges the right side. If the direction sum tends uniformly to zero at large q, the total V_j-weight with marked-pair multiplicity is o(S_j(X)) over all original eligible terminals through X at a hypothetical finite positive derivative. In particular any single moving rational direction, even unbounded, costs O(K^(−1/2)) proportionally.

Indeed u<q follows from v≤1 and r<p, and u≥1 from Δ≥1. Thus p≤2q² and every fixed moment satisfies V_j(m)≪_(x,j)V_j(B)/Δ by the individual cylinder bound on B and T_m>T_B. Set

    N=hr+lp,    S=hr−lp,    X₁=S−(h−l)q,    Y=N−(h+l)q.
    Y>0,        Y²−X₁²=4hl(q(q−1)+Δ).

If u≥2q sqrt(l/h), then l q(q−1)/u≤hu/4 and lv≤1. Thus X₁=hu−lq(q−1)/u−lv≥3hu/4−1≥(3/2)q sqrt(hl)−1. This contradicts (1) at sufficiently large q, uniformly for every h,l. It follows that Δ=uv≤2q/sqrt(hl). As a result

    0≤Y−2sqrt(hl q(q−1))
      =(X₁²+4hlΔ)/(Y+2sqrt(hl q(q−1))) ≪_C 1.

The integer intercept N lies in an interval of uniformly bounded length. For a fixed N all S belong to one residue class modulo 2hl by coprimality. In a defect dyad D≤Δ<2D the variable X₁² occupies an interval of length 4hlD. On either side of zero that allows an interval of length at most 2sqrt(hlD) in X₁. Each intercept has at most 2+2sqrt(D/(hl)) pairs. Apply the 1/Δ kernel and sum from K over successive doubled D to obtain (2). The global assertion follows from sharp-unrestricted-core-gauge-and-marked-pairs.md: all eligible terminal pairs with these offsets satisfy P⁺(B)≤T_B^5 eventually since T_m=T_B rp/Δ≪_x q⁴. All intermediate prime ranks are allowed.

For an arithmetic illustration, take a large prime r and a prime p between r^(3/2) and 2r^(3/2) with r not dividing p−1. Such p exist for all large r by the prime number theorem and the trivial O(sqrt r) count of that one residue class. Choose d=ceil(r^(1/4)), set u=r(r−1)/(r+p−1−1/d), q=r−u and use B=1 with the rational centre x=1−1/q. Then v=1/d, u is comparable with sqrt r, Δ is comparable with r^(1/4), and p/r tends to infinity. The nearest integer h to (p−q)/u is comparable with r. Its l=1 direction satisfies (1) with C=1 eventually, since the rounding error times u is at most u/2, whereas h^(1/4)sqrt(q) is comparable with r^(3/4). The final offset is well above the preexisting 1/r² generic determinant window and below any fixed subpower window for large r. The centres vary in this construction, which illustrates the geometry and supplies no fixed-centre derivative assertion.

Four exact BigInt checks used p the smallest qualifying prime at least r^(3/2). In each row the integer direction is the nearest h, and the width inequality with C=1 passed after taking fourth powers.

| r | p | d | h | Δ |
|---:|---:|---:|---:|---:|
| 101 | 1019 | 4 | 103 | 10100/4475 |
| 1009 | 32051 | 6 | 1010 | 1017072/198353 |
| 10007 | 1001069 | 11 | 10008 | 100130042/11121824 |
| 100003 | 31624217 | 18 | 100004 | 10000500006/571035941 |

The generic pairs outside all assigned thin strips, and small Δ without an adequate aggregate bound, remain open.
