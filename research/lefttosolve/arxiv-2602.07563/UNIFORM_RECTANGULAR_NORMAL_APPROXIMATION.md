# A quantitative normal approximation uniform over rectangular matching problems

Let $Y=(mn/k)C_{k,m,n}$, with the physical exponential-entry matching cost. Write $\mu=\mathbb EY$, $\sigma^2=\operatorname{Var}Y$, $Z=(Y-\mu)/\sigma$, and $\Phi$ for the standard normal distribution function. There is an absolute $C$ such that for every $1\le k\le m,n$,
\[
 \sup_t|\mathbb P(Z\le t)-\Phi(t)|
 \le C(1+\log(k+1))^2/\sqrt{k}.
\]
On **all saturated rectangles** $\min(m,n)=k$ the bound improves to $C/\sqrt{k}$. The latter rate also holds when $\max(m,n)\ge(1+\epsilon)k$, with the constant allowed to depend on $\epsilon$. These estimates use the already proved physical origin disks. They do not identify or exclude all the zeros farther out in the proposed unit disk.

## Uniform lower variance and exponential majorant

In the [physical first-event queue](queue-occupation-transform.md), at a stage $s\in[1,k]$ with $q$ living particles the two competing rates are $m-s$ and $q$. A birth or a terminal arrival advances the stage and a death lowers $q$. Conditional on the sequence of event types, the holding times are independent exponentials with the sums of these rates. The type is independent of the holding time in each exponential race. A terminal state with both rates zero has no holding contribution. The normalized reward for each positive-rate hold is consequently an independent exponential of mean
\[
 a=\frac{mnq}{k(n-k+s)(m-s+q)}\in[0,1],
\]
with a zero-mean hold interpreted as zero. Indeed $q/(m-s+q)\le s/m$ since $q\le s$, and $ns\le k(n-k+s)$. There are at most $k$ horizon events and at most $k$ deaths. Thus $Y$ is a mixture over paths of sums of at most $2k$ independent exponentials of means in $[0,1]$.

For each path, Cauchy–Schwarz bounds the conditional variance below by the square of its conditional mean divided by $2k$. The law of total variance followed by Jensen gives $\sigma^2\ge\mu^2/(2k)$. The exact rectangular mean formula $\mathbb E C=\sum_{i+j<k}[(m-i)(n-j)]^{-1}$ implies $\mu\ge(k+1)/2$, so $\sigma^2\ge k/8$. Independently the path description gives $\mathbb E e^{tY}\le(1-t)^{-2k}$ for $0\le t<1$.

For later use, at any real tilt $x<1$, conditioning on the path still gives independent exponential contributions, now of means $a/(1-xa)\le1/(1-x)$. The mixing probabilities change by the positive path transforms. In particular
\[
 \operatorname{Var}_xY\ge(\mathbb E_xY)^2/(2k),\qquad
 \mathbb E_x e^{tY}\le(1-t/(1-x))^{-2k},\quad 0\le t<1-x.
\]

## The logarithmic coefficients and smoothing

Suppose the physical transform is zero-free on $|z|\le R$ with $0<R\le1/2$. The analytic logarithm $K(z)$ normalized by $K(0)=0$ satisfies
\[
 \Re K(z)\le \log\mathbb E e^{RY}\le-2k\log(1-R)\le4kR.
\]
By the Carathéodory coefficient bound for a function with nonnegative real part (apply it to $4kR-K$), if $K(z)=\sum a_j z^j$ then $|a_j|\le8k/R^{j-1}$ for $j\ge1$. Equivalently this follows by Fourier coefficients of the real part on circles increasing to $R$. Here $a_1=\mu$ and $a_2=\sigma^2/2$ exactly. For $|t|\le R\sigma/2$ the centered, normalized characteristic function therefore has logarithm
\[
 -t^2/2+E(t),\qquad |E(t)|\le \eta |t|^3,\qquad
 \eta=16k/(R^2\sigma^3).
\]
For $|t|\le T=\min(R\sigma/2,1/(4\eta))$ its difference from $e^{-t^2/2}$ has modulus at most $\eta |t|^3e^{-t^2/4}$, using $|e^w-1|\le |w|e^{|w|}$. Esseen's smoothing inequality with standard normal reference now gives an absolute bound
\[
 C\left(\int_0^T\eta t^2 e^{-t^2/4}dt+1/T\right)
 \le C'/(R^2\sqrt{k}).
\]
The last estimate uses $\sigma^2\ge k/8$ and $R\le1$. It continues to hold at the small ranks where the resulting bound exceeds one.

Use [the all-board disk](FINITE_HORIZON_INVERSE_LOG_DISK.md) with $R=[100000(1+\log(k+1))]^{-1}$. For $\max(m,n)\ge(1+\epsilon)k$ the same result gives $R=[100000(1+\log((1+\epsilon)/\epsilon))]^{-1}$ by orienting the larger side as horizon. For every exactly saturated rectangle use $R=1/512$ from [finite-horizon log transport](FINITE_HORIZON_LOG_TRANSPORT.md) and [the square proof](FIXED_SATURATED_ORIGIN_DISKS.md). This proves all three rates.

## Moderate deviations and real tilts

Along any dimension sequence, if $b_k\to\infty$ and $b_k=o(R_k^2\sqrt{k})$, $Z/b_k$ obeys the Gaussian moderate-deviation principle with speed $b_k^2$ and rate $I(y)=y^2/2$. Indeed the same analytic remainder at real argument gives
\[
 b_k^{-2}\log\mathbb E e^{tb_k Z}=t^2/2+O(|t|^3 b_k/(R_k^2\sqrt{k}))
\]
for each fixed real $t$. The Gärtner–Ellis theorem applies since the limit is finite, differentiable on all of $\mathbb R$, and has quadratic growth; exponential tightness also follows by applying the displayed estimate at positive and negative $t$. Thus $b_k=o(\sqrt{k}/(1+\log(k+1))^2)$ works for every dimension sequence, and $b_k=o(\sqrt{k})$ on the fixed-radius families.

There is a tilted version on uniformly nonsaturated families. Let $m,n\ge(1+\epsilon)k$ and take the real tilt $x$ in a fixed compact interval inside $(-1,1)$. The [full-diameter result](UNIFORMLY_NONSATURATED_FULL_DIAMETER_STRIP.md) supplies a common zero-free disk about each such $x$. On this compact interval $\mathbb E_x Y\ge c_0 k$ for an absolute $c_0>0$ if $|x|\le1$. For $x\ge0$ this follows by monotonicity in the tilt and the untilted mean. At $x=-A$, $0<A\le1$, Jensen and the path bound $\mathbb E Y\le2k$ give $\log F(-A)\ge-2Ak$, writing $F(t)=\mathbb E e^{tY}$ here. The cost of any size-$k$ matching is at least the sum of the $k$ smallest entries. The independent spacings of the ordered $mn$ exponentials therefore imply that $Y$ stochastically dominates half a gamma variable of shape $\lceil k/2\rceil$ and rate one: keep the first $\lceil k/2\rceil$ spacings, each having normalized mean weight at least $1/2$. Hence $\log F(-A-t)\le-(k/2)\log(1+t/2)$ for $t>0$. Convexity gives
\[
 \mathbb E_{-A}Y\ge(\log F(-A)-\log F(-A-t))/t\ge k/t
\]
on taking $t=2(e^6-1)$. The tilted conditional variance lower bound and exponential majorant above now give the same smoothing argument with rate $C_{\epsilon,I}/\sqrt{k}$ for the centered, variance-normalized real-tilted law, and the same moderate-deviation scales $b_k=o(\sqrt{k})$.

For the square at tilt zero, centering at the exact mean and dividing by the exact standard deviation are part of the quantitative statement. The known square expectation and variance asymptotics also give the classical limiting normalization $\sqrt{k}(C-\zeta(2))$ with limiting variance $4(\zeta(2)-\zeta(3))$. Wästlund's original paper states that scaling and records the variance asymptotic. Mordant subsequently proved the square assignment central limit theorem by a different argument. The estimates above address the uniform rectangular and quantitative consequences of the W24 zero-free bounds. [Wästlund, arXiv:2602.07563](https://arxiv.org/abs/2602.07563) · [Mordant, arXiv:2608.05123](https://arxiv.org/abs/2608.05123)
