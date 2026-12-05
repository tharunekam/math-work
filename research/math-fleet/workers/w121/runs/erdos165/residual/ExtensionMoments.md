# Independent extensions in triangle-free graphs

Let G be a finite simple triangle-free graph of order n and independence number a. Let I_s be its independent sets of size s. For S chosen uniformly from I_s, let R(S) be the vertices outside S with no neighbor in S, let r=|R(S)|, and let e_R be the number of edges induced by R(S). Write m_s=E_s r, v_s=Var_s r, and h_s=E_s(2e_R). Every neighborhood inside R(S) is independent and extends S. Its size is therefore at most a−s.

## Exact flow across independent-set sizes

There are (s+1)|I_{s+1}| ordered one-vertex extensions of the level s prefixes. For each x in R, the next residual has exactly r−1−deg_R(x) vertices. Summing over ordered extensions and counting each child s+1 times gives

    m_s m_{s+1} = E_s r² − m_s − h_s.

For s<a, some maximum independent set supplies an extension, so m_s>0. Put D_s=(a−s)m_s−h_s. Both D_s and v_s are nonnegative. Rearranging and summing with m_0=n and m_a=0 gives the exact identity

    n + Σ_{0≤s<a} (v_s+D_s)/m_s = a(a+3)/2.

The local graph partition and its sum over possible x are formalized in OneStep.lean. The normalized rational step and telescoping identity are formalized in MomentBudget.lean. The counting of multiplicity s+1 across uniform levels and the graph-level combination are given by the argument above.

## A closed expression for the first two levels

Let d be the mean degree and V the population variance of degree. At s=0 the penalty is a−d. At s=1 it equals

    a−1−d + [d(d−1)+3V]/(n−1−d)                    (a≥2).

Indeed the single-vertex residual has order n−1−deg(u). All removed edges have exactly one endpoint in N(u), because N(u) is independent and every edge touching u also touches N(u). Thus 2e_R=2|E(G)|−2Σ_{x∈N(u)}deg(x). Averaging over u gives h_1=nd−2(d²+V) and v_1=V. In particular m_2=n−2−2d+[d(d−1)+3V]/(n−1−d).

As a finite consequence, equality in n≤a(a+3)/2 is impossible for a≥3. Equality at level zero forces a-regularity. At level one the penalty then equals (a²+1−n)/(n−1−a), forcing n=a²+1. Combining these two formulas gives (a−1)(a−2)=0. The bounds are attained for a=1 by K₂ and for a=2 by C₅.

The first two penalties alone account for only order log(a) when d=a, V=0 and n has order a²/log(a). For the prize, the unresolved issue is aggregate control across a growing number of prefix sizes. At the conjectured coefficient, one would need to show the total penalty is at least a(a+3)/2−(1/2+o(1))a²/log a. The identity by itself supplies no estimate of this strength. On K_{a,a} every nonempty independent set lies in one side and r=a−s, so variance vanishes at every level while the degree deficiency at s≥1 equals (a−s)m_s.

## Nonedge degree check

If every B vertices contain an independent (k−2)-set while G has no independent k-set, the residual of every independent pair has at most B−1 vertices. For each nonedge uv this gives n+codeg(u,v)≤B+1+d(u)+d(v). Summing over nonedges, all length-two paths have nonadjacent endpoints by triangle-freeness, so

    (n−B−1) [choose(n,2)−|E|] + Σ_v choose(d(v),2) ≤ Σ_v d(v)(n−1−d(v)).

Residual.lean proves the threshold and pair inequalities for finite sets and a symmetric relation. The sum here is a double count. enumerate.py verifies the nonedge inequality, both double counts, and the one-step counting identity for every labelled triangle-free graph with at most seven vertices. moments.py separately checks both integer moment identities and positivity constraints at every attainable nonterminal level. Together the enumerations cover 139,730 labelled graphs, 1,945,904 nonedge checks, and 561,997 nonterminal levels. The results files report counts by order.
