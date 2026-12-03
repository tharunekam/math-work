# Two uniform local estimates

## The component with one fixed copy of every color

Let $g\ge2$, $0\le u\le g$, $L=g+2u$, and $p=1-1/g$. Before adding the independent singleton layer, the designated color occurs once with probability $1-u/g$ and three times with probability $u/g$. Put $k=L-d$. If $L\ge3$, the probability that $d$ uniformly chosen positions avoid that color is
\[
\frac{B(k)}{gL(L-1)(L-2)},\qquad
 B(k)=(g-u)k(L-1)(L-2)+u k(k-1)(k-2).
\]
This follows by counting disjoint subsets in the two possible orders. The products give the correct zero probabilities at $k=0,1,2$.

For $1\le k\le L$, the difference $(g-1)B(k)-gB(k-1)$ equals
\[
 (g-k)(g-u)(L-1)(L-2)+u(3g-k)(k-1)(k-2).
\]
It is nonnegative when $k\le g$. When $k>g$, substitute $d=L-k$ and factor the same difference as
\[
 d\bigl[g(g-1)(g-2)+u(2u-d)(4u-d-3)\bigr].
\]
Here $d\le2u-1$, $u\ge1$ and $4u-d-3\ge 2u-2\ge0$. Thus each successive additional draw reduces the avoidance probability by a factor at most $p$. It starts at one, so the degree-$d$ bound is $p^d$. The only admissible case $L<3$ is $g=2,u=0$, for which the avoidance probability is $1-d/g\le p^d$ for $0\le d\le L$.

For an independent singleton layer of $v\le g$ fixed positions, the expected number of allowed $j$-subsets is $\binom vj(1-j/g)\le\binom vj p^j$ for $j\le v$, and zero for $j>v$. Vandermonde convolution multiplies the two generating polynomials, giving all degrees for the combined model. The checked Lean statement is `MO121687.TopHinge.qOne_localGap_nonneg` in `TopQOne.lean`.

## The first put for group sizes at least forty

Let $g\ge40$, $p=1-1/g$, and let $T,Z\le1$ be normalized tilted means with $W=2T+Z\ge c=39/20$. Put $a=40\log(39/40)$. The inequality $1+x\le e^x$ and the bound $a\ge-40/39$ imply
\[
 \frac{3-W}{3-c}\le1+\frac{a(W-c)}{2}
 \le \exp\bigl(a(W-c)/2\bigr).
\]
Indeed $40/39<2/(3-c)$, and $W-c\ge0$. Both sides at the ends are nonnegative since $W\le3$. Squaring and using the exact rational bound $e^{ac}=(39/40)^{78}\ge441/3200=(3-c)^2/8$ gives $(3-W)^2/8\le e^{aW}$. By the ordinary arithmetic–geometric mean inequality and monotonicity of $(1-1/g)^g$,
\[
 (1-T)(1-Z)\le (3-W)^2/8\le e^{aW}\le p^{gW}.
\]
The monotonicity in $g$ also has a purely rational proof. Bernoulli's inequality gives $(1+1/(g^2-1))^g\ge1+g/(g^2-1)\ge1+1/g$. Multiplying by $p^g g/(g+1)$ gives $(1-1/g)^g\le(1-1/(g+1))^{g+1}$.

For a nonnegative increasing tilt $f$, the normalized tilted mean $T$ of a marginal $U/g$ is at least its ordinary mean by covariance. Jensen's inequality bounds the tilted mean of $p^{2U}$ below by $p^{2gT}$; for a second tilt $h$ on $V/g$, the corresponding bound for $p^V$ is $p^{gZ}$. In the application ordinary means $t,z$ satisfy $2t+z=2-2/n\ge39/20$, so the scalar inequality applies to every pair of tilt functions. After omitting zero-mass tilts, then restoring them by nonnegativity, this proves
\[
 N_U(f)N_V(h)\le D_U(f)D_V(h)
\]
where $N$ is weighted integration against $1-U/g$ or $1-V/g$, and $D$ is weighted integration against $p^{2U}$ or $p^V$, respectively.

For a general increasing test $F(i,j)$, set $N_j=N_U(F(\cdot,j)),D_j=D_U(F(\cdot,j))$. The function $j\mapsto D_j$ is nonnegative and increasing. Take $h(j)=D_j$, and put $A=N_V(h), B=D_V(h)$. Then $N_j A\le D_j B$ for every $j$. Integrating against the nonnegative numerator measure on $V$ gives $N_V(N_\bullet) A\le A B$. For $A>0$ cancel it. If $A=0$, the bound $p^{2g}N_j\le D_j$ gives $N_V(N_\bullet)=0$. Thus integration against any jointly increasing test yields a nonnegative first put.

## A sharper cutoff when the dimension is large

For $15\le g\le39$ and $n\ge40$, the first-put proof extends whenever
\[
 8n(g-1)^{2g}\;\ge\;(n+2)g^{2g}.
\]
Set $p=1-1/g$, $P=p^{2g}$, $a=g\log p$, $c=2-2/n$. The lower bound on the sum of tilted means now reads $W\ge c$. The elementary log bounds give $-15/14\le a\le-1$. Also $3-c=1+2/n\le21/20$. Hence $1/(3-c)+a/2\ge0$, so the half-exponential tangent still gives
\[
  (3-W)/(3-c)\le e^{a(W-c)/2}.
\]
At the anchor point, $e^{ac}=P e^{-2a/n}\ge P(1+2/n)$. The stated integer condition gives $P(1+2/n)\ge(1+2/n)^2/8=(3-c)^2/8$. The same argument as above now yields the first-put comparison. The second-put bounds $A\ge13/25$ and $1/2\le B\le61/100$ hold for each integer group size from 15 through 39 by direct rational arithmetic. Thus the integer condition closes the entire component. At $n\ge229$ it holds for every $g\ge15$ by monotonicity of $p^g$ and the exact comparison $(14/15)^{30}\ge(1+2/229)/8$.
