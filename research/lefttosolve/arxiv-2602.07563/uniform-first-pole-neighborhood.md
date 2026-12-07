# Uniform first-pole neighborhoods at every rank

**New all-rank region (not the full conjecture).** Let integers $m,n\ge k\ge2$ describe the independent unit-exponential matching board, write $u=kz/(mn)$, and let $F(u)$ be its normalized physical moment generating function. Write $P(u)=F(u)\prod_{i=1}^k\prod_{d=0}^{i-1}(1-c_{i,d}u)$ for the natural numerator, normalized by $P(0)=1$, where
$$c_{i,d}=\frac{mn(i-d)}{k(n-k+i)(m-d)}.$$
If at least one dimension exceeds $k$, transpose if necessary to arrange $m>k$. Then $P$ is nonzero throughout the **closed complex disk**
$$ |1-u|\le\frac1{5k^2}, $$
and throughout the larger closed half-disk
$$ \Re u\le1,\qquad |1-u|\le\frac1{4k^2}. $$
For the original integral, restrict to its domain $|u|<1$. The two assertions about $P$ use rational continuation, not an assumption that the integral converges at or beyond the pole. In a square $m=n=k$, the previously checked [square local zero classification](ALL_RANK_LOCAL_ZERO.md) excludes zeros on the portion of $|u|<1$ with $|1-u|\le1/(4k^2)$ for $k\ge3$, and the rank-two result covers $k=2$. Thus the latter interior neighborhood is zero-free for every feasible board. In the near-saturated nonsquare regime this improves the worst-case $1/(k^2\log k)$ first-pole neighborhoods of [the earlier phase bound](RECTANGULAR_FIRST_POLE_STRIPS.md). It does not replace the wider strips that that bound may provide for other aspect ratios.

The proof below keeps the exact terminal death-count distribution and the dependence between its normalization and the reference denominators. Simply summing the slopes of all reference poles loses a harmonic logarithm. We instead bound the *complementary* transform relative to its atom, with a dimension-uniform quadratic budget. The physical queue identity and the complementary law are the existing results in [queue-cayley.md](queue-cayley.md), [ALL_RANK_PHYSICAL_ZERO_FREE.md](ALL_RANK_PHYSICAL_ZERO_FREE.md), and [ALL_BOARD_COMPLEMENT.md](ALL_BOARD_COMPLEMENT.md). This is an ordinary mathematical proof, accompanied by a separate exact-arithmetic event-flow replay, not a new Lean verdict or a completion of unrestricted H3.

## 1. No-death normalization and a real comparison

Put $g=m-k>0$, $\delta=1-u$,
$$A_i=c_{i,0},\qquad B_d=c_{k,d}\quad(1\le d<k),\qquad J(u)=\prod_{i=1}^k(1-A_i u)^{-1}\prod_{d=1}^{k-1}(1-B_d u)^{-1}.$$
Define $f(\delta)=F(1-\delta)/J(1-\delta)$ by rational continuation. The reference slots in the complementary law give a positive path mixture for $f$; its atom is $p=k!/k^k$. The normalized queue $Q_{i,d}$ obeys, with $x_i=1-A_i(1-\delta)$,
$$\left((1-d/i)x_i+(d/i)(1-i/m)\right)Q_{i,d}=x_iQ_{i-1,d}+\frac{i-d+1}{m}Q_{i,d-1},$$
where $Q_{i,0}=1$, $Q_{i-1,i}=0$ and the initial row is $Q_{0,0}=1$. At $\delta=0$ this recurrence remains regular for $d\ge1$ since $m>k$. If $P_0=\prod_{i=1}^k(m-i)/m$, the exact identity is
$$f(\delta)=P_0\prod_{d=1}^{k-1}(1-B_d(1-\delta))\sum_{d=0}^k Q_{k,d}.$$
For real $0\le\delta\le1$, all terms of the normalized queue are nonnegative. Set
$$W_{i,d}=\binom id\left(\frac{i}{m-i}\right)^d\quad(0\le d\le i),\qquad W_{0,0}=1.$$
Induction over rows, then degrees, proves $0\le Q_{i,d}\le W_{i,d}$. Indeed for $1\le d<i$,
$$\frac{W_{i-1,d}}{W_{i,d}}=(1-d/i)\left(\frac{(i-1)(m-i)}{i(m-i+1)}\right)^d\le1-d/i,$$
and this preceding-row bound holds also at $d=i$ with the absent entry zero. The same-row identity is
$$\frac{i-d+1}{m}W_{i,d-1}=\frac di\left(1-\frac im\right)W_{i,d}.$$
Substitution gives the claimed majorant since $x_i\ge0$ and the pivot for $d\ge1$ is strictly positive. At $\delta=0$ the last row has $x_k=0$, so $Q_{k,d}=W_{k,d}$ exactly. Using $1-B_d=dg/[k(m-d)]$ and $\sum_d W_{k,d}=(m/g)^k$ in the identity for $f$ gives $f(0)=p$ directly.

## 2. Keep the exact last-row attenuation

For $1\le d\le k$ write
$$ b_d=\frac{dg}{km},\qquad \beta_d=\frac{m(k-d)}{dg},\qquad V_d=\frac{Q_{k,d}}{W_{k,d}},\qquad V_0=1.$$
Here $\beta_k=0$, and for $d<k$ we have $\beta_d=B_d/(1-B_d)$. Define
$$ r=\frac{(k-1)g}{k(g+1)},\qquad \rho_d=\frac{Q_{k-1,d}}{(1-d/k)W_{k,d}}\quad(1\le d<k),\qquad \rho_k=0.$$
The preceding majorant gives $0\le\rho_d\le r^d$; also $0<r<1$. Since the last pivot is $b_d(1+\beta_d\delta)$, its recurrence is
$$ (1+\beta_d\delta)V_d=V_{d-1}+\delta\beta_d\rho_d.$$
This includes the terminal degree $d=k$, with no unavailable previous-row term. Consequently
$$ V_d\prod_{\ell=1}^d(1+\beta_\ell\delta)=1+\sum_{j=1}^d\delta\beta_j\rho_j\prod_{\ell=1}^{j-1}(1+\beta_\ell\delta). \tag{1} $$
Under the weights $W_{k,d}/\sum_e W_{k,e}$ the count $D$ is precisely $\operatorname{Bin}(k,\theta)$ with $\theta=k/m$. This is an algebraic binomial weighting, not a claim that the original untilted death count is binomial. Dividing the exact formula for $f(\delta)$ by $f(0)$ and using (1) therefore gives
$$\frac{f(\delta)}p=E\left[\prod_{\ell>D}^{k}(1+\beta_\ell\delta)\left(1+\sum_{j=1}^{D}\delta\beta_j\rho_j\prod_{\ell<j}(1+\beta_\ell\delta)\right)\right]. \tag{2}$$
All factors in (2) are nonnegative at the real argument considered here. The inclusion of $\beta_k=0$ is convenient: all empty products, including $D=k$, equal one.

## 3. A quadratic budget without a logarithm

Assume $0\le\delta\le1$ and $h=\delta mk/g\le1$. Then $\delta\beta_j\le h/j$. The prefix product in (2) is bounded by
$$\prod_{\ell<j}(1+\beta_\ell\delta)\le\prod_{\ell=1}^{j-1}(1+1/\ell)=j.$$
Thus even the entire source sum is at most
$$ h\sum_{j\ge1}r^j=h\frac{r}{1-r}=\delta k(k-1). \tag{3}$$
For the other factor, expand its product as a polynomial in $h$. All coefficients are nonnegative, so $h^a\le h$ for positive integers $a$ gives the pointwise bound
$$\prod_{\ell>D}^k(1+\beta_\ell\delta)\le\prod_{\ell=D+1}^k(1+h/\ell)\le1+h\left(\frac{k+1}{D+1}-1\right).$$
The exact binomial identity
$$ E\frac{k+1}{D+1}=\frac{1-(1-\theta)^{k+1}}\theta\le\min(k+1,1/\theta)$$
follows from $\binom kd(k+1)/(d+1)=\binom{k+1}{d+1}$. Its excess over one is bounded by $\min(k,g/k)$. Hence the expected tail factor is at most
$$1+h\min(k,g/k)\le1+\delta k(k+1). \tag{4}$$
For the last inequality, $h\min(k,g/k)=\delta\min(mk^2/g,m)$. If $g\le k^2$, use $m\le k^2+k$; if $g\ge k^2$, use $m/g=1+k/g\le1+1/k$. Both cases give (4).

Combining (2)--(4) proves the real inequality
$$1\le\frac{f(\delta)}p\le(1+\delta k(k+1))(1+\delta k(k-1))\le(1+\delta k^2)^2. \tag{5}$$
The lower bound follows also from the complementary path expansion. The upper bound retains the binomial averaging that a direct product-of-slopes estimate misses. In particular (5) holds at $s=1/(3k^2)$, since $h=(1/k+1/g)/3\le1/2$ and $s\le1$.

## 4. Transfer the real bound to complex neighborhoods

For any actual holding scale $a$ with $a<1$, the integer dimensions imply $1-a\ge1/k^2$. Here are all cases. If $d=0$ and $a<1$, then $n>k$ and $i<k$; hence
$$1-A_i=\frac{(n-k)(k-i)}{k(n-k+i)}\ge\frac{k-i}{k(i+1)}\ge1/k^2.$$
If $1\le d\le i<k$, the square-board scale is the maximum as either dimension decreases to $k$, and
$$1-c_{i,d}\ge1-\frac{k(i-d)}{i(k-d)}=\frac{d(k-i)}{i(k-d)}\ge1/k^2.$$
If $i=k$ and $d\ge1$, use $g\ge1$ to get
$$1-c_{k,d}=\frac{dg}{k(k+g-d)}\ge\frac{d}{k(k+1-d)}\ge1/k^2.$$
This also covers the zero holding scale (a padded slot has $a=0$). Thus $\beta(a)=a/(1-a)\le k^2$ whenever $a<1$.

Use the reference matching of slots from [ALL_BOARD_COMPLEMENT.md](ALL_BOARD_COMPLEMENT.md). A path ratio for actual scale $a$ paired to reference scale $A\ge a$ is
$$\frac{1-A+A\delta}{1-a+a\delta}=q+b\,G_a(\delta),\quad q=\frac{1-A}{1-a},\quad b=\frac{A-a}{1-a},\quad G_a(\delta)=\frac{\delta}{1-a+a\delta},$$
if $a<1$. Both coefficients are nonnegative. If $a=1$ then $A=1$, and the ratio is identically one after cancellation. The actual path weights are fixed probabilities. Expanding the finite products of these ratios gives $f$ as a constant $p$ plus a positive linear combination of products containing at least one $G_a$; the constant is exactly $f(0)$. This rational identity holds near $\delta=0$ (all uncanceled denominators there are nonzero), independently of whether the physical integral is finite there.

Let $\epsilon=1/(5k^2)$ and $s=\epsilon/(1-2k^2\epsilon)=1/(3k^2)$. For $|\delta|\le\epsilon$ and $a<1$,
$$ |G_a(\delta)|\le\frac{\epsilon}{1-a-a\epsilon}\le\frac{s}{1-a+a s}=G_a(s).$$
The first denominator is positive by the gap bound. The second inequality after cross-multiplication is exactly $\epsilon\le s(1-2\beta(a)\epsilon)$. If instead $\Re\delta\ge0$ and $|\delta|\le\epsilon'=1/(4k^2)$, then $|1-a+a\delta|\ge1-a$, and the same comparison holds with $s=\epsilon'/(1-k^2\epsilon')=1/(3k^2)$; its needed inequality is $\epsilon'\le s(1-\beta(a)\epsilon')$.

In either region the term-by-term absolute value of the nonconstant path expansion is bounded by its value at $s$. Equation (5) therefore yields the **uniform margin**
$$ |f(\delta)-p|\le f(s)-p\le\frac79p,\qquad |f(\delta)|\ge\frac29p>0. $$
The original numerator equals $f(\delta)$ times the product of the unused internal pivots $1-c_{i,d}(1-\delta)$ for $1\le d<i<k$. All these are nonzero in the asserted regions by the gap bound, also at $\delta=0$. For $|u|<1$ the physical transform equals the rational function and all its denominator factors are nonzero. This proves the two stated regions for nonsquare boards and the physical consequence. Transposition preserves the integral and the natural numerator, as in the existing physical-board symmetry.

## Reproduction and remaining obstacle

The [exact checker](check_uniform_first_pole_neighborhood.py) uses a separate unnormalized event-flow computation with rational complex pairs to cross-check the normalized recurrence, equation (2), both real bounds, the pivot gaps, and the claimed complex margin on exact rational test points. The [receipt](UNIFORM_FIRST_POLE_NEIGHBORHOOD_RECEIPT.json) preserves the actual output and hashes. These checks corroborate the algebra, not the continuum proof by sampling. No claim of an independent human review or official Lean acceptance is made. The zero-free disk away from this first-pole neighborhood for comparable dimensions and unrestricted ranks is still the parent H3 obstacle.
