# An all-rank closed-disk count by localized Jensen estimates

For every integer matching board $m,n\ge k\ge2$, its cleared numerator $P$ in $u=kz/(mn)$ has **at most $Ck\log(2k)$ zeros in $|u|\le1$**, with algebraic multiplicity. Their fraction among the $k(k-1)/2$ reciprocal eigenvalues is $O(\log(2k)/k)$. The disk centered at the point of tangency satisfies the additional estimate
$$
 \#\{P(u)=0:|u-1|\le k^{-2}\}
 \le \frac{(2k-1)\log(2)/2+2k\log3}{\log(3/2)} .
$$
The latter estimate counts zeros on *both* sides of the conjectured circle. The W24 owner independently obtained the same full-disk order by tilting onto a fixed slit compact and invoking earlier pole-side caps. Here the endpoint estimate uses a local Jensen calculation directly on the full polynomial.

I independently checked the [original Fourier-bump proof](../closed-unit-disk-zero-count.md), SHA-256 `57d5fa67f73c799eac98278d578126998f316689ece715c69c868e6d6be24bdf`. Its $O(k^{4/3}\log(2k))$ bound follows with the stated Fourier and paired-root normalizations. The argument below removes the need to compare global smoothed angular counts on a shrinking arc.

## Each scale away from the tangent point

Use $u(w)=4w/(1+w)^2$ and $G(w)=F(u(w))$. For $|u|\le1$ away from $u=1$, the inverse conformal map in the disk is single-valued and preserves multiplicity. Set $d=1-|w|$. Since $|1+w|^2\ge4|w|$, the parallelogram identity gives the exact constraint
$$
 |1-w|^2=2(1+|w|^2)-|1+w|^2\le2d^2.
$$
If $s\le d\le2s$, $0<s\le1/4$, put $c=1-3s$. Then
$$
 |w-c|^2=9s^2-6s\Re(1-w)+|1-w|^2
       \le9s^2-6sd+2d^2\le5s^2 .
$$
The last quadratic is convex in $d$ and equal to $5s^2$ at both endpoints. Use the larger circle $|v-c|=8s/3$, entirely inside the unit disk. For any unimodular $b$, $|1-bv|\ge1-|v|\ge s/3$, whence $|1-bc|/|1-bv|\le9$. Every inverse holding factor has the form $(1+v)^2/[(1-bv)(1-\bar bv)]$. Its modulus divided by its positive real value at $c$ is at most $4\cdot9^2=324$, since $|1+v|/(1+c)\le2$. The [positive path mixture](../unit-disk-zero-mass.md) has at most $2k-1$ holdings on each path. Its value $G(c)>0$, so the triangle inequality and positivity give
$$
 |G(v)|/G(c)\le324^{2k-1}.
$$
Jensen on this larger circle bounds the number in $|w-c|\le\sqrt5\,s$ by $(2k-1)\log324/\log(8/(3\sqrt5))$. This is independent of $s,m,n$. When $d\ge1/2$, a fixed origin-centered Jensen estimate at radii $1/2,3/4$ gives another $O(k)$ contribution. Summing the interior estimate on dyadic bands meeting $1/k\le d\le1/2$ costs $O(k\log(2k))$.

## The endpoint disk, including possible cancellations at one

For $d\le1/k\le1/2$ the exact threshold gives $|1+w|^2\ge4|w|\ge2$ and hence
$$
 |1-u|=|1-w|^2/|1+w|^2\le d^2\le k^{-2}.
$$
It remains to count all numerator zeros in this last disk, including $u=1$ itself. Put $t=k^{-2}$, $c_0=1-t$, and $R=3t$. The value $P(c_0)>0$ since $F(c_0)>0$ and each pivot denominator there is positive. Along $u=c_0+R e^{i\phi}$ a trajectory normalized at $c_0$ has factors $1/(1-v e^{i\phi})$, where $v=R\alpha/(1-c_0\alpha)\ge0$. The trajectory weights after normalization are still probabilities. On the half-circle $\cos\phi\le0$ every factor has modulus at most one. Where $\cos\phi>0$, use $|1-ve^{i\phi}|^2=(v-\cos\phi)^2+\sin^2\phi$. Averaging the resulting envelope on the full circle gives
$$
 \int\log|F(c_0+R e^{i\phi})/F(c_0)|\,\frac{d\phi}{2\pi}
         \le (2k-1)\log(2)/2 .
$$
This uses the finite path rational identity away from isolated zeros or poles; their logarithmic singularities are integrable. No disk of convergence of the original MGF is assumed on the integration circle.

For a full denominator pivot the normalized log mean on the same circle is exactly $\log^+(R\alpha/(1-c_0\alpha))$. Each term is at most $\log3$. A positive term requires $1-\alpha<2t\alpha\le2t$. On the actual triangular grid, $1-\alpha\ge j(k-i)/k^2$ by comparison with the square pivot. Hence $j(k-i)<2$. The axes contain $2k-1$ eligible indices and both factors positive permits at most the one pair $(1,1)$. The denominator mean is bounded by $2k\log3$. The identity $P=DF$ now bounds the normalized logarithmic mean of $P$ by the sum of these two estimates. Jensen applies to the entire polynomial, counting every zero in $|u-1|\le t$ with weight at least $\log(3/2)$ since $|u-c_0|\le2t$. This proves the displayed endpoint bound and finishes the full closed-disk count. Numerator/denominator cancellations at one or on the Jensen circle do not affect the polynomial computation.
