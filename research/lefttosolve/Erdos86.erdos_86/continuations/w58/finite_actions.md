# A finite test for agreement among translated directional edge indicators

Let $I$ be a set of $k\ge1$ directions in any square-free spanning
subgraph of $Q_n$. Give the vertices the uniform probability measure
$\mu$. Let $f_i(x)$ be the indicator of the edge from $x$ in direction
$i$, let $R_jf(x)=f(x+e_j)$, and put
$p_i=\int f_i\,d\mu$ and $\rho=k^{-1}\sum_{i\in I}p_i$.
Write $v_+=\max(v,0)$ and $\|v\|_1=\int|v|\,d\mu$.

Choose an arbitrary function $h_i:Q_n\to[0,1]$ of mean $p_i$ for each
$i\in I$. Then

$$
 (2\rho-1)_+^2
 \ \le\ \frac{\rho}{k}
     +\frac1{k^2}\sum_{\substack{i,j\in I\\ i\ne j}}
                       \|R_jf_i-h_i\|_1.                              \tag{1}
$$

In particular, the functions $h_i$ may be obtained by applying the
same vertex permutation to every $f_i$. No commutation condition on
that permutation is needed. Optimizing each $h_i$ separately only
strengthens the bound.

## Proof

Let $f=k^{-1}\sum_i f_i$, $h=k^{-1}\sum_i h_i$, and $w_i=f_i h_i$.
All sums here use indices in $I$. Pointwise,
$w_i\ge f_i+h_i-1$ and $w_i\ge0$. Thus
$k^{-1}\sum_i w_i\ge(f+h-1)_+$.

For $i\ne j$, square-freeness yields

$$
 w_i(f_j+R_i f_j-1)_+\ \le\ (h_i-R_j f_i)_+ .
$$

Indeed, if the left side is positive, $f_i=f_j=R_i f_j=1$. The fourth
edge is absent, so $R_jf_i=0$ and both sides equal $h_i$. For $j=i$
the left side is exactly $w_i$, using $R_i f_i=f_i$. Also
$(h-R_i f)_+\le k^{-1}\sum_j(h_j-R_i f_j)_+$ by convexity. Using
$(a+b)_+\le a_++b_+$ and $0\le w_i\le1$ gives

$$
 w_i(f+h-1)_+
 \le\frac1k\left[
  w_i+\sum_{j\ne i}(h_i-R_jf_i)_+
      +\sum_j(h_j-R_i f_j)_+\right].
$$

Set $a_{ij}=\|R_jf_i-h_i\|_1$. Since each pair has equal means,
$\int(h_i-R_jf_i)_+\,d\mu=a_{ij}/2$. Since $f_i$ is binary,
$p_i=\int h_i\,d\mu$ and $R_i f_i=f_i$, we also have
$\int w_i\,d\mu=p_i-a_{ii}/2$. Average in $i$ and integrate. The
diagonal terms cancel and the off-diagonal terms appear twice with
coefficient $1/2$. Therefore

$$
 \int(f+h-1)_+^2\,d\mu
 \le \frac{\rho}{k}+\frac1{k^2}\sum_{i\ne j}a_{ij}.
$$

Jensen's inequality gives (1), since $\int(f+h)\,d\mu=2\rho$.

## An integer bound from pairs of active directions

Let $a_{ij}=\|R_j f_i-h_i\|_1$. For every integer $r\ge1$,

$$
  2rk(2\rho-1)
  \ \le\ r(r+1)+\sum_{i\ne j}a_{ij}.                                 \tag{2}
$$

At a uniformly chosen vertex $x$, select conditionally independent
binary variables $B_i$ with mean $h_i(x)$ and form
$Z=\#\{i:f_i(x)=B_i=1\}$. If two directions $i,j$ are counted,
at least one of $R_jf_i(x)$ and $R_if_j(x)$ vanishes by
square-freeness. Thus, pointwise in both $x$ and the binary choices,

$$
 Z(Z-1) \le 2\sum_{i\ne j}B_i(1-R_j f_i(x)).
$$

Each unordered pair in $Z$ has a missing edge in at least one of its
two ordered positions, which are specific to that pair. Since $R_jf_i$
is binary and has the same mean as $h_i$,
$2\int h_i(1-R_jf_i)\,d\mu=a_{ij}$. Integrating the pair count gives
$\mathbb E[Z(Z-1)]\le\sum_{i\ne j}a_{ij}$. Also
$\mathbb EZ=\sum_i\int f_i h_i\,d\mu\ge k(2\rho-1)$.
For integral $Z$, $(Z-r)(Z-r-1)\ge0$, or
$2rZ\le Z(Z-1)+r(r+1)$. Taking expectations proves (2).
Only $r=1,\ldots,k$ need be considered for the upper bound on $\rho$:
for $r\ge k$, the pointwise linear lower bound on $Z(Z-1)$ weakens
when $r$ increases, since $Z\le k$.

In particular $r=1$ at zero off-diagonal error gives the exact bound
$\rho\le(k+1)/(2k)$. The alternating example below attains it. This
improves the finite zero-error estimate obtained directly from (1).

## Computing the least error and combining blocks

On a finite cube the error minimum is attained with binary $h_i$.
For a fixed row $i$ let $b_i(x)=\sum_{j\in I\setminus\{i\}}R_jf_i(x)$.
Up to a constant independent of $h_i$, its integrated contribution
is the integral of $h_i(x)(k-1-2b_i(x))$. Place the $p_i2^n$ ones of
$h_i$ at vertices of largest $b_i(x)$, breaking ties arbitrarily.
Any fractional feasible choice is no better by the same rearrangement.

Partition the $n$ directions into nonempty blocks $I_b$ of sizes $k_b$.
Write $A_b$ for the off-diagonal error sum in (1) divided by $k_b^2$.
Weighted Cauchy–Schwarz gives

$$
 (2\rho_{\rm all}-1)_+
 \le\sqrt{\frac{\#\{b\}}{n}+\sum_b\frac{k_b}{n}A_b}.
$$

Thus a sequence of graphs with $o(n)$ blocks and vanishing weighted
average error satisfies the asymptotic half-density bound. A positive
limiting excess forces a positive error on every such family of
partitions.

For an explicit family where the criterion applies, take all edges in
one direction, and in each other direction $i$ take those with even
parity on the bits outside $i$. Every face involving the full direction
has three edges; every other face has two. The density is
$(n+1)/(2n)$. For the full block use $h_i=1-f_i$ in each ordinary
direction and $h_i=1$ in the full direction. Then the off-diagonal
error is exactly zero for every $n$. In even dimensions translation by
the all-ones vector is a single vertex permutation realizing those same
predictions.

The finite replay in the accompanying Python file uses integer counts.
It checks the stronger integral inequality before Jensen, as well as
both inequalities (1) and (2), including all $r=1,\ldots,k$, on the indicated finite corpus.
