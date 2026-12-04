# Near-tangential zeros of a positive Laplace transform

The moving-boundary Blaschke argument proposed by the W24 coordinator has the following truncated first-moment form. Let $f(z)=\int_{[0,\infty)}e^{-zt}\,d\mu(t)$ for a probability law with $p=\mu(\{0\})>0$. For each zero $\xi=x+iy$ in the open right half-plane, counted with multiplicity, put $\theta(\xi)=x/|\xi|$. For $0<\delta\le1$,
$$
 \sum_{\theta(\xi)\ge\delta}\theta(\xi)
 \le C\log(4/\delta)\log(1/p),\qquad
 C=\frac{2}{\log2\,\log(13/10)}.
$$
Consequently, for every $\varepsilon>0$,
$$
 \sum_{\xi}\theta(\xi)^{1+\varepsilon}
 \le C(\log4+1/\varepsilon)\log(1/p).
$$

**Proof.** For $r>0$, set $a=\delta r/4$. On $\Re z>a$ we have $|f(z)|\le f(a)$. Apply the finite Blaschke-product inequality there, evaluating at $r$, to obtain
$$
 \sum_{x>a}\frac12\log\left(1+
 \frac{4(r-a)(x-a)}{(r-x)^2+y^2}\right)
 \le \log f(a)-\log f(r).
$$
Indeed, send $r$ to the origin of the unit disk by the half-plane conformal map, divide $f/f(a)$ by the Blaschke factors from any finite selection of zeros, and apply the maximum principle on circles approaching the boundary. Taking the supremum over finite selections gives the displayed estimate. On $|\xi|\le r\le 2|\xi|$ and $\theta\ge\delta$, one has $a\le x/2$, $r-a\ge3r/4$ and $(r-x)^2+y^2\le5|\xi|^2$. The summand is at least $\tfrac12\log(1+3\theta/10)\ge\tfrac12\log(13/10)\theta$. Its integral over this interval in $dr/r$ gains the factor $\log2$. Tonelli applies. The right integral is $\log(4/\delta)\log(1/p)$ by first taking finite cutoffs, using the substitution $a=\delta r/4$, and passing to the endpoint limits $f(0)=1$, $f(\infty)=p$. A second application of Tonelli against $\varepsilon\delta^{\varepsilon-1}d\delta$ gives the power bound.

For the true square comparison law $T$, use the transform tilted by $3/4$. A physical numerator zero $u$ in the closed unit disk, away from the pole $u=1$, gives $\xi=(1-u)^{-1}-1/4$ with $\Re\xi\ge1/4$. Its contribution has the same multiplicity. The tilted atom is $p_0/\mathbb E e^{3T/4}$, where $p_0=(k-1)!/k^{k-1}\ge e^{-k}$. Conditional on any trajectory, $T$ is a sum of $2k-1$ independent standard exponentials with coefficients in $[0,1]$, and consequently $\mathbb E e^{3T/4}\le4^{2k-1}$. The truncated first moment is therefore $O(k\log(4/\delta))$ for all square ranks. This covers every scale of approach to $u=1$.

**Endpoint.** For $f(z)=1/4+(3/4)e^{-z}$ the exact zeros are $\log 3+(2j+1)\pi i$. Thus the first moment diverges, the truncated first moment grows as $\log(1/\delta)$, and the $1/\varepsilon$ growth is necessary. A finite rational example gives unbounded first moments with the same atom. Set
$$
 f_N(z)=\tfrac14+\tfrac34(1+z/N)^{-N}.
$$
This is a mixture of one empty path and a path of $N$ exponential holdings of scale $1/N$. Its zeros are $N(\exp((\log 3+(2j+1)\pi i)/N)-1)$. For $0\le j\le c\sqrt N$, choose a fixed $c>0$ sufficiently small. The real parts are at least $(\log 3)/2$ for all sufficiently large $N$ by $\cos t\ge1-t^2/2$ and $e^t\ge1+t$. The real parts are also uniformly bounded above, and $|\Im\xi_j|\le 3(2j+1)\pi$. Hence $\sum\theta(\xi_j)\gg\log N$ while $p=1/4$ throughout. The possible improvement specific to matching trajectories remains open.
