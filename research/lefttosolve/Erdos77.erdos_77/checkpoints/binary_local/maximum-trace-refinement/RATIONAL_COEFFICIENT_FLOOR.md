# Lower limit of the mixed-neighbor coefficient

Suppose $a\le b$ and a trace argument bounds every degree in both colors by $bD/a$, where $D=R(k,k)-1$ and $a>0$. For a maximum red-degree vertex put $r=d_R$, $s=d_B$ and $m=r+s$. The graph proof gives $rs\le mD$. Expanding $(bD-ar)(bD-as)\ge0$ and dividing by $D$ gives
\[
 a(b-a)m\le b^2D.
\]
The proposed exact finite step is $a(b-a)R_{k+1}\le b^2R_k$, including the two-vertex shift. An arbitrary trace-width certificate $a k\le b(t+1)$ with $(t+1)(L+k)\le D$ gives the needed rational degree bound.

For all choices of integers $0<a<b$, the multiplier is at least four, since $b^2-4a(b-a)=(b-2a)^2$. Consequently a sequence that grows by a factor at most 4 in *every* step satisfies every resulting rational inequality at *every* step, regardless of the level conditions one uses to trigger them. The already documented [W16 oscillating sequence](../../ramsey_cluster/ScaleOscillation.md) has alternating factors 2 and 4 and distinct normalized-root limits $2^{4/3}$ and $2^{5/3}$. It works simultaneously for the complete rational family. This rules out obtaining convergence from these scalar one-step consequences alone. The formal sources give the universal scalar implication and actual finite graph bridge.

## Why simply increasing the trace width cannot give a sub-four bound

If $k\le 2t$ and $h\ge1$, then
\[
   4^k h^{2(k-t)}\le(4h)^k\le(h+1)^{2k}.
\]
Thus $L=4^k$ satisfies the projected weighted inequality at or above half-width. The elementary upper $R_k\le4^k$ gives $R_k-1<L$. This counterexample is to an implication between scalar inequalities. It does not assert that such a trace population occurs in a graph. In particular the projection cannot, by itself, pay the low traces and obtain one-color degree ceiling below $2D$ through a width greater than $k/2$. This also addresses the simpler degree-sum route around the mixed coefficient's floor.

For each $p\ge2a$ the pure rectangle argument is sharp in integer arithmetic. Taking $D=a(p-a)$, red degree $p(p-a)$ and blue degree $ap$ gives $m=p^2$ and $rb=mD$, with both degree caps satisfied. Actual-graph realizability imposes additional restrictions.
