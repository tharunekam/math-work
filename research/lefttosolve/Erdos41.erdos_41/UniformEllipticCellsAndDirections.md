# Uniform cell inequalities for the elliptic pair-weight grid

The fixed-degree sign computations in *RationalEllipticCell.md* and *RationalGeometricPairCharges.md* may be replaced by identities valid at every truncation order and every rational conditioning parameter. This keeps the finite grid and integer floors while avoiding long coefficient tables.

For an integer $h\ge0$, write $c_j=4^{-j}\binom{2j}{j}$ and $P_h(z)=\sum_{j=0}^h c_jz^j$. The polynomial identity
\[
2(1-z)P'_h(z)=P_h(z)-(2h+1)c_hz^h
\]
follows coefficient by coefficient from $2(j+1)c_{j+1}=(2j+1)c_j$. Differentiating $(1-z)P_h(z)^2$ and integrating its finite polynomial term by term at zero consequently gives the exact identity
\[
1-(1-z)P_h(z)^2 =
(2h+1)c_h z^{h+1}\sum_{j=0}^h\frac{c_j}{h+j+1}z^j
=:E_h(z).
\]
In particular $E_h$ is nonnegative and nondecreasing on nonnegative arguments. For $0\le z<1$, $P_h(z)\le(1-z)^{-1/2}$.

Put $z_u=u-u^2$ for $0\le u\le1$. Then $u P_h(z_u)^2$ is nondecreasing in $u$. To see this, take $v\le u$. If $z_v\le z_u$, compare both factors directly. Otherwise $1-E_h(z_u)\ge1-E_h(z_v)$, and the other nonnegative factor $u/(1-z_u)$ is also nondecreasing. Indeed
\[
u(1-z_v)-v(1-z_u)=(u-v)(1-uv)\ge0.
\]
Multiplying gives the desired comparison, including the endpoints.

Define $F_h(t)=\int_0^t P_h(v^2-v^4)\,dv$, which is a rational polynomial. The preceding comparison says that $tP_h(t^2-t^4)$ is nondecreasing for $0\le t\le1$. For $0<\alpha<1$ and $\alpha t\le v\le t$, it follows that
\[
\alpha t\,P_h(v^2-v^4)\le vP_h(v^2-v^4)\le tP_h(t^2-t^4).
\]
Average over this cell. For $t>0$ the result is
\[
\frac{\alpha[F_h(t)-F_h(\alpha t)]}{(1-\alpha)t}
 \le P_h(t^2-t^4)
 \le \frac1{\sqrt{1-t^2+t^4}}.
\]
The cell factor at $t=0$ can be taken by polynomial evaluation. This proves the required finite geometric-cell bound simultaneously for all offsets $t=\alpha^d$, all mesh parameters, and all moment orders. No approximation of a Riemann integral is used to sum the offsets: the finite differences telescope exactly.

The integer directions have a separate rational refinement. For $\sigma=(1+t^2)/2$ start at $g_0=1$ and set
\[
g_{j+1}=\frac{2g_j}{1+\sigma g_j^2}.
\]
If $e_j=1-\sigma g_j^2$, direct multiplication gives $e_{j+1}=[e_j/(2-e_j)]^2$. Let $k_0=2$ and $k_{j+1}=(2k_j-1)^2$. Then $0\le e_j\le1/k_j$ uniformly in $0\le t\le1$. The first four new denominators are $9,289,332929,443365544449$. The rational directions are at least one because the recurrence increases a positive $g_j$ whenever $\sigma g_j^2\le1$.

Already the second refinement is
\[
g_2=\frac{8(3+t^2)}{17+14t^2+t^4}.
\]
Its squared residual is exactly $(1-t^2)^4/(17+14t^2+t^4)^2\le1/289$. Given integer disk radius $D\ge2$, take $x=\lfloor Dtg_j\rfloor,\ y=\lfloor Dg_j\rfloor$. Then $x^2+y^2\le 2D^2$. Since $1+t\le2(1+t^2)g_j$, the signal satisfies
\[
xt+y\ge(D-2)(1+t^2)g_j
       \ge (D-2)\sqrt{1-1/k_j}\,\sqrt{2(1+t^2)}.
\]
Thus any integer $E$ satisfying $k_j E^2\le(k_j-1)(D-2)^2$ is a valid retained signal radius. Both coordinates are rational floors. Taking $j=2,D=10000,E=9976$ already supports the cubic-price computation in *FirstEllipticCellPrice.md*. Higher refinement orders apply without changing the proof.

For direct integer evaluation, represent $\sigma=a/b$ and $g_j=X/Y$ with positive denominators. Keep the exact nonnegative residual numerator $e=bY^2-aX^2$. The next triple may be computed as
\[
X'=2bXY,\qquad Y'=bY^2+aX^2,\qquad e'=b e^2.
\]
It satisfies $aX'^2+e'=bY'^2$. If $k e\le bY^2$, then $(2k-1)e\le bY^2+aX^2=Y'$ and so $(2k-1)^2 e'\le bY'^2$. These two integral identities suffice to certify all finite refinement steps.

Combining the uniform cell estimate with this rational signal and $1+t^6=(1+t^2)(1-t^2+t^4)$ recovers the finite rank-grid bound with $E$ replacing the ideal signal radius. All the other ingredients remain the finite integer packing, minimal-shift, and endpoint ledger in *ParameterizedPairGrid.lean* and *FiniteEllipticCubicPrice.md*. Increasing the radius and the refinement order makes the relative radial loss tend to zero. Four rational steps already put the squared radial loss below $2.3\cdot10^{-12}$, before the two floor losses.

## Explicit geometric parameters for any relative precision

Let $p\ge3$, set $A=D=2^{2p+10}$, $J=A^2$, $h=k=p$, $M=pA$, and use retained signal $E=D-3$. Choose a refinement order $j$ with $2^j\ge2p+10$. The denominator recurrence gives $k_j\ge2^{2^j}\ge A$, so $k_j E^2\le(k_j-1)(D-2)^2$. Put $\delta=1/A$, let $I=\int_0^1(1-t^2+t^4)^{-1/2}\,dt$, and let $C_*=4I^2/3$.

In the finite geometric price formula the endpoint lower estimate replaces $I$ by $I-\tau$ with $\tau=(7/3)4^{-p}$. Indeed $t^2-t^4\le1/4$ and $c_i\le1$, hence the integral tail beyond $h$ is at most $4^{-p}/3$. The physical tail beyond $M$ costs at most $2\cdot4^{-p}$. Since $1\le I\le2$, one gets
\[
2\Theta-1\ge \delta^{-1} I(1-\tau-3\delta).
\]
Here $\Theta$ uses the truncated endpoint with the physical tail removed. The elementary bounds $4\delta(1-3\delta)\le1-r^4\le4\delta$, $1-r^{12}\le12\delta$, $r^{12}\ge1-12\delta$, and $J-M-A=J(1-(p+1)\delta)$ now give
\[
\frac{\text{finite price}}{C_*}\ \ge\
\frac{(1-3\delta)^4(1-6\delta)(1-12\delta)
(1-(p+1)\delta)^2(1-\tau-3\delta)^2}
{(1+\delta/2)(1+\delta/6)}.
\]
The factor $1-6\delta$ covers $(E/D)^2$. Applying $(1-x)^n\ge1-nx$ and $1/(1+x)\ge1-x$ bounds the total relative loss by $(2p+39)\delta+2\tau$. For $p\ge3$ it is below $2^{-p}$, since $(2p+39)/1024+14/3<2^p$. Thus these explicit parameters give a finite geometric comparison strictly greater than $(1-2^{-p})C_*$. The numerical parameters have bit lengths $O(p)$, and the formulas use $p+1$ moment coefficients and $O(\log p)$ rational direction updates. The physical grid itself has exponentially many ranks and offsets.
