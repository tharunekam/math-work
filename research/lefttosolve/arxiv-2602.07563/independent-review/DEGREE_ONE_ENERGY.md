# First-degree energy of the sorted matching queue

Let $1\le k\le n\le m$, $k/m\le 1/30$, $b=n-k$ and $|u|<1$.
For $1\le x\le k$ set
$$
 U_x=\frac{m(x-1)}{m-x},\quad a_x=\frac{nx}{k(b+x)},\quad
 G_x=U_x(1-a_xu),\quad h_x=\frac{mx}{k(m-x)}.
$$
The input is $r_0=0$ and $(1+G_x)r_x=G_xr_{x-1}+h_x$.
Write $s_x=r_x-r_{x-1}$.

## The two stage estimates

Subtracting successive rows gives $s_x=B_xs_{x-1}+\Delta h_x/(1+G_x)$
for $x\ge2$, with $B_x=G_{x-1}/(1+G_x)$. Comparing the modulus of the
fractional-linear coefficient at $u$ with its value at $-1$ gives
$|B_x|\le 1-1/(3x)$. The ordering assumption is used in the exact numerator
of the comparison condition, which has factor $m-b-x\ge0$.

When $b\le k$, put $H_x=1+G_x-G_{x-1}$, $f_x=k\Delta h_x$, and
$P_x=f_x/H_x$. The three real sequences $f_x,\Delta U_x,\Delta(Ua)_x$
are increasing on $2\le x\le k$, and take values in $[0,2],[0,2],[0,3]$,
respectively. The identity
$$
 U_x(1-a_x)=(k-x)\frac{b}{k}\frac{x-1}{b+x}\frac{m}{m-x}
$$
gives $|H_x|\ge 12/25$. Hence $|P_x|\le5$. The identity for a difference
of quotients gives
$$
 |P_x-P_{x-1}|\le W_x-W_{x-1},\qquad
 W_x=3f_x+9\bigl(\Delta U_x+\Delta(Ua)_x\bigr)\le51.
$$
Since $B_2=0$ and $ks_x-P_x=B_x(ks_{x-1}-P_x)$, induction gives
$|ks_x-P_x|\le W_x$, so $k|s_x|\le56$.

For $b\ge k$ one has
$ |1+G_x|\ge1+(x-1)(k-x)/(2k)$.
At $2x\le k$, the forcing is at most $8/(xk)$, exactly the amount
allowed by the contraction for the induction invariant $|s_x|\le24/k$.
At $2x>k$, $x\ge2$ gives $x-1\ge k/4$ and the forcing is at most
$16/(k(k-x+1))$. The first stage satisfies $|s_1|\le2/k$, also at $k=1$.

## Summing both statistics

Define $T(k,r)=\sum_{a=r+1}^{k}1/a$ and
$L_x=(60+16T(k,k-x))/k$. Both stage estimates imply $|s_x|\le L_x$.
Because $L_x$ increases with $x$, summing $s_1,\ldots,s_x$ proves
$|r_x|/x\le L_x$ as well. Using
$\sum_{r=0}^{k-1}T(k,r)=k$ and $\sum_{r=0}^{k-1}T(k,r)^2\le2k$ yields
$$
 \sum_{x=1}^k \max\{|s_x|,|r_x|/x\}^2
 \le \frac{3600+1920+512}{k}\le\frac{8000}{k}.
$$
The Lean endpoint is `WastlundQueueDegreeOne.rectangle_energy` in
`QueueDegreeOneRectangle.lean`. It accepts the literal coefficients $G_x,h_x$,
including the rank-one and shorter-side saturated cases.
