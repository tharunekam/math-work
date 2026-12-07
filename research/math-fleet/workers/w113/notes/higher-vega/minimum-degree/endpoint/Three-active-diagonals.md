# A mass obstruction when all three outer diagonals are active

Use the six-landmark classification with $A_i,B_i$ each of mass $t_i$, $s=\sum_i t_i$, $h=1/3-s>0$, and internal phase $X_i$ of mass $x_i=t_i+h$. Indices run cyclically modulo three. A diagonal is active if there is an actual edge between $A_i$ and $B_i$. The graph is finite, maximal triangle-free and has minimum weighted degree at least one third, with all physical vertex weights positive.

**Theorem.** If all three diagonals are active, then $\min_i t_i>2h$ and $\max_i t_i-\min_i t_i>h$. In particular $s>7/24$. For an ordinary graph on $n$ vertices the stronger bounds $\min_i t_i\ge 2h+3/n$ and $s\ge7/24+5/(4n)$ hold. If two diagonals $i,j$ are active, then $x_k<1/6$ for the complementary phase, every $t_i>h$, and $s>1/4$.

## Positive vertex covers in an active diagonal

Let $e_i$ be the smaller of the physical masses of the two distinguished opposite landmarks lying in $A_i,B_i$. Both are adjacent to every vertex of $X_i$. Every vertex of $A_i$ or $B_i$ needs at least $x_i$ mass in the opposite matching class and $X_i$ combined, since its other two possible neighboring classes total $s-t_i$. Its vertical degree is consequently at least $x_i-t_i=h>0$. The two distinguished landmarks have no neighbors in their opposite matching classes, by the absence of triangles.

If $a\in A_i,b\in B_i$ are adjacent, their two $X_i$ neighborhoods are disjoint. The two diagonal degrees therefore sum to at least $2x_i-x_i=x_i$. Each diagonal degree is at most $t_i-e_i$ on account of the unavailable opposite landmark, so each is at least $h+e_i$. Every weighted vertex cover of this active bipartite graph has mass at least $\alpha_i=h+e_i$. If it includes all nonisolated vertices on one side, their mass is at least the degree of an active vertex on the other side. Otherwise, the whole neighborhood of an omitted nonisolated vertex lies in the cover. For every vertex of $X_i$ its vertical nonneighbors form such a cover. Its missing vertical mass is at least $\alpha_i$.

The total allowed neighbor mass of a vertex of $X_i$ is $1/3+x_i$. Its minimum degree allows at most $x_i$ missing mass altogether. It can thus miss at most $x_i-\alpha_i=t_i-e_i$ in the other two internal phases. If both $i,j$ are active, $X_i$ and $X_j$ have an edge: an empty pair would give $x_j\le t_i-e_i$ and $x_i\le t_j-e_j$, contradicting $h>0$. At an edge between these phases, the two non-neighborhoods cover $X_k$. Hence
$$
 x_k\le t_i+t_j-e_i-e_j,\qquad 2x_k\le 1/3-e_i-e_j.
$$

## The first and last appearances of a phase

Apply the common threshold order of the three internal phases. An active diagonal makes every vertex of its phase have positive width, since it misses vertical mass. No two different active phases may occupy the same threshold level. In the three-active case the vertex order is therefore a finite phase sequence with homogeneous ties. A vertex in phase $i$ is adjacent to every lower vertex of phase $i+1$ and every higher vertex of phase $i-1$, and to no others in the internal phases.

Write $c_i$ for the mass of $X_i$ already encountered. At a step of phase $i$, its internal degree is precisely $c_{i+1}+x_{i-1}-c_{i-1}$. Its vertical degree is at most $2t_i-\alpha_i$. Combining these bounds with the degree floor yields
$$
       c_{i+1}-c_{i-1}\ge\alpha_i+t_{i+1}-t_i. \tag{1}
$$
At the very first step all counts vanish. Thus $\max t_i-\min t_i\ge\min_i\alpha_i$.

Rotate labels so that $t_0$ is minimal. At the first phase-0 step, (1) forces $c_1>0$. An earlier phase-1 step, taken while $c_0=0$, gave $c_2\ge\alpha_1+t_2-t_1$. Hence by the first phase-0 step, $c_1\ge\alpha_0+\alpha_1+t_2-t_0$. At least one phase-2 step is still to come. Otherwise $c_2=x_2$ at the first phase-0 step, and (1) gives $c_1\ge x_1+\alpha_0+t_2-t_0>x_1$. At that later phase-2 step, (1) gives $c_1\le c_0+t_2-t_0-\alpha_2\le t_2+h-\alpha_2$. Consequently
$$
 \min_i t_i\ge\alpha_0+\alpha_1+\alpha_2-h
       = 2h+e_0+e_1+e_2.
$$
Adding three copies of this bound and the range bound yields $s\ge7h+3\sum_i e_i+\min_i e_i$. The claimed estimates follow from $s+h=1/3$.

If there are exactly two active phases, distinct phases still cannot tie: every pair includes an active phase. Set $\alpha_i=0$ on the single inactive phase and retain $\alpha_i=h+e_i$ on the other two. The order and (1) therefore still hold. On an active phase, a diagonal edge and the unavailable distinguished landmarks give $x_i\le2(t_i-e_i)$, hence $t_i\ge h+2e_i$. If a minimum is attained there, $\min t_i>h$. Otherwise rotate so that its unique minimum is the inactive phase 0. The inequalities $t_1>t_0$ and $t_2>t_0$ force respectively an earlier phase 1 and a later phase 2 at the first phase-0 step, exactly as above with $\alpha_0=0$. Thus $t_0\ge\alpha_1+\alpha_2-h=h+e_1+e_2>h$. This proves $s>3h$, equivalent to $s>1/4$. For at least one active diagonal its individual mass already exceeds $h$, so $s>1/6$.

At the level of the weak cumulative inequalities with $e_i=0$, equality in the $7/24$ threshold is possible. In units of $h$, take $(t_0,t_1,t_2)=(2,2,3)$ and increase the three cumulative counts by unit steps in the order $22\,111\,000\,22$. Each step meets (1) with $\alpha_i=h$, and the final counts are $(3,3,4)$. This example establishes sharpness only for the weak cumulative inequality system. It is not claimed as a physical graph with those masses.

The common order and active-phase purity are proved in [the original threshold-order note](https://github.com/tharunekam/math-work/tree/b987a02bb5e45b0f3dc52bd36c66ebfd2ecad571/research/math-fleet/workers/w113/notes/higher-vega/minimum-degree).
