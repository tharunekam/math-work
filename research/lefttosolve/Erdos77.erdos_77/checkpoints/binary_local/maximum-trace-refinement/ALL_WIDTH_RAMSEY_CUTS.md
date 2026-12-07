# All-width upper cuts for a Ramsey neighborhood

Let $G$ and its complement be $(k+1)$-clique-free. Fix a vertex $v$ and a largest red clique $I$ inside the red neighborhood of $v$. Put $m=|I|$, let $N$ count its outside neighbors, and let $D=R(k,k)-1$. For an outside neighbor $x$ write $u_x$ for its number of red adjacencies into $I$. The common red-blue cap bounds the number of misses in each coordinate by $D$. Thus $\sum_x u_x\ge mN-mD$.

For every $r\le m$, double counting $r$ red edges from one outside vertex to distinct pins gives
\[
 \sum_x \binom{u_x}{r}\le
   \binom mr\,[R(m-r+1,k+1)-1].
\]
For an $r$-subset $J\subseteq I$, an outside red clique of size $m-r+1$ adjacent to every member of $J$ would replace $I\setminus J$ and enlarge the chosen clique. The opposite color already avoids $K_{k+1}$.

For $0\le d\le m$ and $s\ge0$, the discrete supporting line
\[
 \binom{x}{s+1} + d\binom ds\ge\binom d{s+1}+x\binom ds
\]
follows from the monotone Pascal increments $\binom{x+1}{s+1}-\binom{x}{s+1}=\binom xs$. Summing it over all outside neighbors yields the closed inequality
\[
 N\left[\binom d{s+1}+(m-d)\binom ds\right]
 \le \binom m{s+1}\,[R(m-s,k+1)-1]+mD\binom ds
\]
when $s+1\le m$. A positive coefficient on the left gives an explicit integer upper bound on $N$ by division. This uses every trace; rows on either side of the chosen tangent index contribute to the same inequality.

At $m=2t$ and $N\ge 2D$, the mean number of present coordinates is at least $t$. It follows for every $r$ that
\[
 N\binom tr\le\binom{2t}{r}\,[R(2t-r+1,k+1)-1].
\]
When $N=2D$ the thresholds are the necessary layer means of the balanced trace construction. Thus the comparison applies to arbitrary trace widths on the necessary side. The separate balanced construction supplies a near-attaining trace family when its numerical capacity test passes. Existence of all edges among those vertices remains a further mathematical requirement.

An explicit finite certificate tests every $m<k$. Bound the outside population either by the full-face cap $R(m+1,k+1)-1$ or one of the affine cuts above. When each possible $m$ gives degree below $K$, both color degrees in the critical graph are below $K$, which forces $R(k+1,k+1)\le 2K$.

The executable census considers one deterministic maximum clique in every one of 202,013 neighborhoods among all 33,867 labeled graphs on one to six vertices. It substitutes the measured maximum coordinate deficiency and measured face loads, a stronger numerical test than substituting Ramsey upper bounds. All 1,028,342 cut comparisons hold, including 78,705 positive comparisons in neighborhoods with nonconstant trace widths. There are 3,168 equalities in this last collection. The separate previously kernel-verified Ramsey table through $(10,10)$ supplies no new numerical degree record in this calculation: all 64 ordered cells retain their previous first-level degree upper bound. The all-width inequalities and the associated infeasibility test are the new statements here.
