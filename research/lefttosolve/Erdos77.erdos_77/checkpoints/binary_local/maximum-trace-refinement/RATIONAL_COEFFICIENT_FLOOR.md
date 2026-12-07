# Lower limit of the mixed-neighbor coefficient

Suppose $a\le b$ and a trace argument bounds every degree in both colors by $bD/a$, where $D=R(k,k)-1$ and $a>0$. For a maximum red-degree vertex put $r=d_R$, $s=d_B$ and $m=r+s$. The graph proof gives $rs\le mD$. Expanding $(bD-ar)(bD-as)\ge0$ and dividing by $D$ gives
\[
 a(b-a)m\le b^2D.
\]
The proposed exact finite step is $a(b-a)R_{k+1}\le b^2R_k$, including the two-vertex shift. An arbitrary trace-width certificate $a k\le b(t+1)$ with $(t+1)(L+k)\le D$ gives the needed rational degree bound.

For all choices of integers $0<a<b$, the multiplier is at least four, since $b^2-4a(b-a)=(b-2a)^2$. Consequently a sequence that grows by a factor at most 4 in *every* step satisfies every resulting rational inequality at *every* step, regardless of the level conditions one uses to trigger them. The already documented [W16 oscillating sequence](../../ramsey_cluster/ScaleOscillation.md) has alternating factors 2 and 4 and distinct normalized-root limits $2^{4/3}$ and $2^{5/3}$. It works simultaneously for the complete rational family. This rules out obtaining convergence from these scalar one-step consequences alone. The formal sources give the universal scalar implication and actual finite graph bridge.