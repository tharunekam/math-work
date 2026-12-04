# Shifted concavity of the finite square profile and a three-quarter-power tube

Let $C_k$ be the minimum perfect matching cost on the $k$-by-$k$ board with independent rate-one exponential entries. Put $u=z/k, t=k^2(1-u)$, and
\[
  \mathbb E e^{ku C_k}=\frac{(k-1)!}{k^{k-1}}(1-u)^{-(2k-1)}S_k(t).
\]
For every $k\ge2$ the function
\[
       q\longmapsto \log S_k\!\left(\frac{q}{1+q/k}\right)
\tag{1}
\]
is concave on $0<q<\infty$. The limiting profile $S$ has concave logarithm on the entire positive axis. In particular, for every $0<\epsilon<1$,
\[
 1\le r\le(1-\epsilon)k,\qquad |h|\le\frac{\sqrt{\epsilon}}{32}r^{3/4}
       \quad\Longrightarrow\quad S_k(r+ih)\ne0.                    \tag{2}
\]
For the limit, $r\ge1, |h|\le r^{3/4}/16$ implies $S(r+ih)\ne0$. These finite conclusions apply to the actual matching transform and may be intersected with its conjectured disk. An all-rank proof of nonvanishing on that entire disk remains open.

## The threshold representation

Use the finite positive Poisson product, its positive reciprocal-Laplace measure, and the growth estimate from `SQUARE_FINITE_POISSON_TUBE.md` (Git blob `8fc93a083c822fd2a908604c02876aa54cdedc4a`). The underlying holding lengths $E_1,\ldots,E_{k-1}$ are independent unit exponentials. Write $T_j=\sum_{i\le j}E_i$, $T_0=0$, and $s(v)=i$ for $T_{i-1}\le v<T_i$. For real $t>0$ the product is
\[
 S_k(t)=\mathbb E_E\prod_{j=1}^{k-1}(1+I_j(t)/k),\quad
 I_j(t)=\int_0^{T_j}\exp\!\left[-\int_0^v c_{s(w)}(t)\,dw\right]dv,
 \quad c_i(t)=\frac{ki/t-1}{k-i}.
\]
Take $1/q=1/t-1/k>0$. Then $c_i=d_i/q+r_i$, where
\[
      d_i=\frac{ki}{k-i}>0,\qquad r_i=\frac{i-1}{k-i}\ge0.
\]
Define $A(v)=\int_0^v d_{s(w)}dw$ and $R(v)=\int_0^v r_{s(w)}dw$. Introduce an independent unit-rate exponential threshold $H$. Stop at the first time $R(v)=H$, or at $T_{k-1}$ if the threshold is never reached, and call this time $V$. For $v<T_{k-1}$, conditional on the holding lengths, $\Pr(V>v)=e^{-R(v)}$. In particular
\[
 I_j(t)=\mathbb E_H\int_0^{T_j\wedge V}e^{-A(v)/q}dv.
\]
The same threshold may be used for each individual expectation. The product above is a product of these conditional integrals.

For fixed $H>0$, write $Z_i=A(T_i\wedge V)$. Each $Z_i$ is concave in the vector of nonnegative holding lengths. The initial stage has zero $r$-rate and contributes $Z_1=d_1E_1$. For $i\ge2$ let $P_l=\sum_{b=2}^l r_b E_b$ with $P_1=0$, and $w_l=d_l/r_l=kl/(l-1)$ for $l\ge2$. The exact expression is
\[
 Z_i=d_1E_1 + w_i\min(P_i,H)
            +\sum_{l=2}^{i-1}(w_l-w_{l+1})\min(P_l,H).                \tag{3}
\]
Indeed the $r$-hazard used in stage $l\ge2$ is $\min(P_l,H)-\min(P_{l-1},H)$, and multiplying by $w_l$ converts it to $d$-hazard. The $w_l$ decrease and each capped affine function is concave. This proves the assertion, including rank two where only the initial stage occurs.

Let $J(q,z)=q(1-e^{-z/q})$. The perspective of $1-e^{-z}$ is jointly concave for $q>0,z\ge0$ and is nondecreasing in $z$. With $Z_0=0$, changing variable to $A$ in each interval gives
\[
 \int_0^{T_j\wedge V} e^{-A(v)/q}dv
   =\sum_{i=1}^j\frac{J(q,Z_i)-J(q,Z_{i-1})}{d_i}
   =\frac{J(q,Z_j)}{d_j}
       +\sum_{i=1}^{j-1}\left(\frac1{d_i}-\frac1{d_{i+1}}\right)J(q,Z_i).
\tag{4}
\]
The $d_i$ increase. Hence (4) is jointly concave in $q,E$ by (3) and the monotone composition rule. Expectation over $H$ preserves this concavity. So do composition of $I_j$ with the increasing concave function $x\mapsto\log(1+x/k)$ and summation over $j$. The integrand for $S_k(q/(1+q/k))$ with respect to Lebesgue measure on $E$ has logarithm $\sum_j\log(1+I_j/k)-\sum_i E_i$ on the positive orthant. Prékopa's marginal theorem proves (1). Integrability holds on every $q$-section, for example $I_j\le q/d_1$. Restriction to compact $q$-intervals gives a jointly integrable version of the theorem if needed.

Local uniform convergence $S_k(t)\to S(t)$ on $\Re t>0$ was proved in `SQUARE_SPACINGS_POISSON_PROFILE.md` (blob `dc25b4e8328ba758721cfd0e48b9b842b1be034f`). It and positivity $S_k(x),S(x)\ge1$ give pointwise convergence in (1) to $\log S(q)$, proving concavity of the limiting logarithm. Equivalently its Poisson integral has the pathwise representation
\[
 B(q)=\sum_{j\ge1}\frac{q}{j(j+1)}(1-e^{-A_j/q}),\qquad
 A_j=\sum_{i=1}^j iE_i.
\]
This follows by (4) with $d_i=i$, no threshold and the terminal term bounded by $q/j$.

## Centered reciprocal-Laplace tilts

Put $g_k(a)=\log S_k(1/a)$. By the positive reciprocal-Laplace representation, $-g_k'(a)=M_k(a)$ is the tilted mean of the Laplace variable and $g_k''(a)=W_k(a)$ is its variance at $a>0$. Differentiation is justified by integrability at $a/2$. The growth bound $0\le g_k(a)\le64a^{-1/2}$ and Jensen give
\[
          M_k(a)\le 128\sqrt2\,a^{-3/2}.
\]
For $a>1/k$, use $q=(a-1/k)^{-1}$ in (1). Its second derivative with respect to $q$ equals $q^{-4}g_k''(a)+2q^{-3}g_k'(a)$. Thus
\[
        W_k(a)\le\frac{2M_k(a)}{a-1/k}
        \le\frac{256\sqrt2}{1-1/(ka)}a^{-5/2}.                       \tag{5}
\]
At $1/t=a+ib$, take the tilted characteristic function, rotating it by $e^{ibM_k(a)}$. Its real part is at least $1-b^2 W_k(a)/2$ since $\cos v\ge1-v^2/2$. Thus the profile is nonzero whenever the last quantity is positive.

If $t=r+ih$ satisfies (2), then $a=r/(r^2+h^2)$ and $1/(ka)=(r/k)(1+h^2/r^2)\le(1-\epsilon)(1+\epsilon/1024)\le1-\epsilon/2$. Also
\[
    |b|a^{-5/4}=\frac{|h|}{r^{3/4}}(1+h^2/r^2)^{1/4}
               \le (\sqrt{\epsilon}/32)(1+1/1024)^{1/4}.
\]
By (5), $b^2W_k(a)/2\le (256\sqrt2/1024)\sqrt{1+1/1024}<1$. This proves (2). Rank one has $S_1=1$.

For the limiting statement one can pass the same centered variance estimate through finite ranks. Local uniform convergence near each positive $a$, positivity and convergence of logarithmic derivatives imply $g_k''(a)\to g''(a)$ with $g(a)=\log S(1/a)$. For an improved constant put $f(x)=\log S(x)$. It is nondecreasing, concave, has limit zero at zero, and satisfies $f(x)\le64\sqrt x$. Consequently $0\le f'(x)\le f(x)/x\le64/\sqrt x$. Direct differentiation gives $g''(a)=2a^{-3}f'(1/a)+a^{-4}f''(1/a)\le128 a^{-5/2}$. At a fixed $a,b$, the rotated finite characteristic functions converge to $e^{-ib g'(a)}S(1/(a+ib))/S(1/a)$. Their real parts in the limit are at least $1-b^2g''(a)/2$. For $r\ge1, |h|\le r^{3/4}/16$ one has $64b^2a^{-5/2}\le(64/256)\sqrt{1+1/256}<1$, completing the proof.

## Reference for the marginal theorem

A. Prékopa, “On logarithmic concave measures and functions,” *Acta Scientiarum Mathematicarum (Szeged)* **34** (1973), 335–343.
