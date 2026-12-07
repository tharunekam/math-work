# A direct bound on the distribution of medium prime divisors

Let $H<T_{np}\le2H$ for positive successor labels $m=np$, where $p=P^+(m)\le H^v$, with a fixed $0\le v<1/2$. Put $L=\log H$, $\ell=\log L$, $d=1-2v$, and for a predecessor define

$$
r(n)=L^{-1}\log n,\qquad J(n)=L^{-1}\sum_{q\mid n}\log q\,\log(q/L).
$$

For every fixed $b,t,\varepsilon>0$, the following family contains only boundedly many labels in each dyad:

$$
 J(n)-(\log b-t/2)r(n)
 \ \le\ \frac{td}{4}-\frac{b(1-e^{-t})}{t}-\varepsilon.       \tag{1}
$$

This counting statement is unconditional at any fixed interior centre $x$. It allows an arbitrary number and arrangement of medium primes. At a finite positive derivative its cumulative child potential is $o(\log\log X)$, and at a rational centre its total positive child potential is finite.

**Proof.** For a uniform sample from a nonempty set of $N$ distinct labels, let $u_q$ be the fraction of their predecessors containing $q$, and put $A=L^{-1}\sum_q(\log q)u_q^2$. Write bars for averages over the list. After removing the two final primes, distinct predecessors still have symmetric difference of logarithmic weight at least $dL-O_x(1)$, by cross-multiplication of the two Euler ratios in the same fine window. This remains valid if one final prime occurs in the other predecessor. Consequently

$$
2(\bar r-A)\ge d(1-1/N)-O_x(1/L).                              \tag{2}
$$

For $s>0$ define $g(s)=\max_{0\le u\le1}\{u\log(b/s)-tu^2/2\}$. Applying its defining inequality prime by prime gives

$$
\bar J\ \ge\ (\log b)\bar r-tA/2-L^{-1}\sum_q(\log q)g(q/L).
$$

The sum tends to $\int_0^b g(s)\,ds=b(1-e^{-t})/t$. Indeed $g(s)=\int_0^1(\log(b/s)-tz)_+\,dz$. For each fixed $c>0$, prime number theorem and partial summation give $L^{-1}\sum_q\log q\,(\log(cL/q))_+=L^{-1}\int_2^{cL}\vartheta(y)\,dy/y\to c$. This is uniformly bounded for $c\le b$, so integrate over $c=be^{-tz}$ by dominated convergence. The error depends only on $L,b,t$, with uniformity over every list of labels.

Combining with (2) yields

$$
\bar J-(\log b-t/2)\bar r
\ge (td/4)(1-1/N)-b(1-e^{-t})/t-o(1).
$$

If every label satisfies (1), then $N\le td/[4(\varepsilon-o(1))]$. Moreover (1) bounds $r(n)$ uniformly: terms of $J-(\log b-t/2)r$ are negative only below $b e^{-t/2}L$; all such negative terms cost $O_{b,t}(1)$, whereas each unit of log height above $e b e^{-t/2}L$ costs at least one. The contribution of all smaller primes to $r$ is $O_{b,t}(1)$ by the prime number theorem. Thus the individual-weight estimates from the [rough-product note](rough-product-bounded-lists.md) apply to each bounded list.

**A stronger explicit cubic threshold.** Put $r_0=1-v$, $F(r)=r\log r-r$ and $B(n)=(L\ell^2)^{-1}\sum_{q\mid n}(\log q)^3$. Assuming finite upper density, or an interior rational centre on this positive shell, choose any fixed $t>0$ and define

$$
\Delta_v(t)=r_0\log\left(\frac{t}{1-e^{-t}}\right)-\frac t4 .
$$

For every $\eta<\Delta_v(t)$ the family $B(n)\le r_0+2(F(r_0)+\eta)/\ell$ has bounded size and the same potential bounds. The [energy-floor argument](medium-primes-at-cubic-floor.md) gives $r(n)=r_0+o(1)$ and $J(n)\le F(r_0)+\eta+o(1)$ uniformly. In (1) choose $b=r_0t/(1-e^{-t})$. The difference between its right-side threshold and the upper bound just obtained for the left side tends to $\Delta_v(t)-\eta$ because $r_0-d/2=1/2$.

For every $v<1/2$ the gain is positive for small $t>0$, since $\Delta_v'(0+)=(1-2v)/4$. Its maximum is attained at the unique positive solution of $r_0(t^{-1}-(e^t-1)^{-1})=1/4$. Strict negativity of the second derivative follows from $2\sinh(t/2)>t$. For $v=1/4$, the maximum lies between $0.12948$ and $0.12949$. Even $t=2$ proves the explicit choice $\eta=1/10$: $e^2<8$ gives $2/(1-e^{-2})>16/7$, and $\log(16/7)>2[9/23+(9/23)^3/3]>4/5$.

For successors restricted also by $p\ge H^a$ for fixed $0<a\le v$, distinct low supports have coarse separation $aL-O_x(1)$ since $R_n=x+O(H^{-a})$. Distinctness follows already from $1-2v>0$. Equations (1) and (2) then hold with $d=\max(a,1-2v)$. In the cubic threshold replace $-t/4$ by $-(t/2)(r_0-d/2)$.

The bound measures the actual prime-size profile. Counts or cubic sums above this interval can still furnish the divergent short-successor excess.
