# Exactly one simple zero between the first two residual poles

For every pair of integers $3\le k<m$, the saturated $m$-by-$k$ matching numerator in the variable $u=z/m$ has **exactly one zero, counted with multiplicity**, in the real interval
$$
  1+\frac{m-k}{m(k-1)}<u<1+\frac{m-k+1}{m(k-2)}.
$$
It is consequently the first positive real zero and is simple. The [first-two-poles calculation](SATURATED_FIRST_ZERO.md) identifies the endpoints, including the double second pole at surplus one. The [high-aspect result](HIGH_ASPECT_UNIQUENESS.md) separately gives the sharp displacement in its asymptotic regime. The theorem here concerns the real interval for all aspect ratios. It does not count complex zeros elsewhere.

## A positive sum with one exceptional trajectory

Put $K=k-1$, $a=m-k$, $x=m(u-1)$ and $\theta=(x+1)/(m-1)$. The endpoints in $x$ are $x_1=a/K$ and $x_2=(a+1)/(K-1)$. Parametrize the interval by
$$
 \tau=(x-x_1)K(K-1)/(K+a)\in(0,1),\qquad
 \theta=1/K+\tau/[K(K-1)] .
$$
Use the independent endpoint expansion (1) of [HIGH_ASPECT_UNIQUENESS.md](HIGH_ASPECT_UNIQUENESS.md), derived by telescoping the conditional spacing moments. At birth $b=1,\ldots,K$ the chosen endpoint $j_b$ ranges from zero to $b$. The endpoint weights are positive and sum to one, with $p_{b,0}=\lambda_1$, $p_{b,j}=\lambda_{j+1}-\lambda_j$ for $0<j<b$, and $p_{b,b}=1-\lambda_b$, where $\lambda_s=us/(x+s)$. The choices are independent before the spacing factors are applied. For $H_s=k-s$ and $1\le s\le K$, define
$$
 h_s=\#\{b:j_b<s\le b\},\quad e_s=H_s-h_s,\quad c_s=sa-xH_s.
$$
Here $H_1=K$, so $e_1$ is the number $n$ of nonzero endpoints. For $s\ge2$ the numbers $c_s$ are positive in the open interval. Indeed $H_s\le K-1$ gives $c_s>(s-1)a-1\ge0$. The all-zero endpoint configuration is the only one with $h_1=K$ and therefore the only one with a negative last-spacing denominator. Divide the residual transform by the all-zero weight and by its positive spacing factors at $s\ge2$. Its sign is then the sign of $Z(x)-1$, where
$$
 Z(x)=(K\theta-1)\sum_{J\ne0}
 \frac{\prod_b r_{b,j_b}}{1-h_1\theta}\,
 T(J),\quad
 T(J)=\prod_{s=2}^K\frac{c_s}{c_s+(x+s)e_s},
 \quad r_{b,j}=p_{b,j}/p_{b,0}.
 \tag{1}
$$
More precisely the transform is $Z-1$ times a positive, finite, differentiable function throughout the interval. Thus a positive derivative of $Z$ at a crossing gives a simple numerator zero. All the nonexceptional denominators are positive in (1). Also $Z(x_1)=0$ by continuous extension.

**Right side of the interval.** The configurations with one nonzero endpoint equal to $1$ have $T=1$ and $h_1=K-1$. For $b\ge2$ their relative weight is $q(x)=x/(x+2)$; for $b=1$ it is $v(x)=x(m-1)/(m+x)$. Hence
$$
  Z(x)>\frac{\tau}{1-\tau}[(K-1)q(x)+v(x)]. \tag{2}
$$
The inequality is strict because $K\ge2$ and other configurations contribute. At $x_1$, $q=a/(a+2K)$ and $v=a/(K+1)$. For $a\ge2$ the bracket is at least its value $1$ at $a=2$, proving $Z>1$ when $\tau\ge1/2$. For $a=1$ and $K\ge4$, use $v\ge q$ and $x\ge(8/5)/K$ at $\tau=3/5$. Then $Kq\ge(8/5)/(2+(8/5)/K)\ge2/3$. Thus $Z>1$ for $\tau\ge3/5$. For $a=1$, $K=2,3$ we use $\tau\ge2/3$ instead: the bracket at $x_1$ is $(K-1)/(2K+1)+1/(K+1)>1/2$. The bracket increases with $x$ in all these comparisons. It remains to show that $Z$ increases before the corresponding cutoff.

## Endpoint comparison on the left side

All derivatives below are with respect to $x$. A nonzero endpoint has relative weight
$$
 r_{b,j}=\frac{x(x+1)}{(x+j)(x+j+1)}\quad(0<j<b),\qquad
 r_{b,b}=\frac{x(x+1)(m-b)}{(m+x)(b+x)}.
$$
Its logarithmic derivative is at least $\beta(x)=2/[x(x+2)]>0$. Indeed, the two negative reciprocals from the denominator are no larger in sum than $1/(x+1)+1/(x+2)$. For a given configuration, its nonterminal logarithmic loss is
$$
 f(J)=-T'(J)/T(J)=\sum_{s=2}^K
   \frac{s(m-s)e_s}{c_s[c_s+(x+s)e_s]} .\tag{3}
$$
It increases in every endpoint, while $T(J)$ decreases in every endpoint.

Fix the set $A=\{b:j_b>0\}$, of size $n\ge1$. Prior to multiplication by $T$, conditional endpoint labels in $A$ are independent, with probabilities proportional to their positive relative weights. The terminal factor is constant given $A$. A decreasing nonnegative function and an increasing function of independent ordered coordinates have nonpositive covariance. This follows by the one-variable independent-copy identity and induction conditioning on one coordinate. Thus weighting this product law by $T$ can only decrease the mean of $f$. For $b\in A$ with $b\ge s$, telescoping the weights gives
$$
 \Pr(j_b\ge s\mid j_b>0)=\frac{1-\lambda_s}{1-\lambda_1}
    =\frac{(m-s)(x+1)}{(m-1)(x+s)} .
$$
Consequently the unweighted mean of $e_s$ is bounded by $n$ times this probability. For integer $e_s>0$ use $c_s+(x+s)e_s\ge c_s+x+s$ in (3). The resulting weighted mean of $f$, given $A$, is at most $nS(x)$, where
$$
 S(x)=\frac{x+1}{m-1}\sum_{s=2}^K
  \frac{s(m-s)^2}{(x+s)c_s(c_s+x+s)} .\tag{4}
$$
This function is increasing throughout the open interval: $(x+1)/(x+s)$ increases, and $c_s,c_s+x+s$ are nonincreasing ($H_s\ge1$). Let $\nu$ be the probability law formed by normalizing the positive summands in (1). Taking the weighted logarithmic derivative of (1) now gives
$$
 \frac{Z'}Z \ge \frac1{x-x_1}+
  E_\nu\frac{K-n}{(m-1)(1-(K-n)\theta)}
  +(\beta-S)E_\nu n . \tag{5}
$$
In particular $S<\beta$ suffices. An independent sufficient test follows directly from (1): since $f(J)\le\sum_{s\ge2}H_s/c_s$, equation (1) has positive logarithmic derivative if
$$
             (x-x_1)\sum_{s=2}^K H_s/c_s<1 .\tag{6}
$$

## All surpluses at least two

Use $\tau\le1/2$. If $a\ge K$, put $D=\sum_{s=2}^K H_s/c_s(x_1)$. The identity $c_s(x_1)=ka(s-1)/K$ gives
$$
 (x-x_1)D\le \frac{K+a}{2ka(K-1)}[K H_{K-1}^{(1)}-(K-1)]<1/2,
$$
where $H_ell^{(1)}=\sum_{j=1}^ell 1/j$. For the strict inequality use $H_{K-1}^{(1)}\le K/2$ and $(K+a)/a\le2$. Since $c_s(x)=c_s(x_1)-(x-x_1)H_s$, the left side of (6) is at most $(x-x_1)D/[1-(x-x_1)D]<1$.

For $2\le a<K$, write $z_0=(a+1/2)/(K-1)$, so $x\le z_0$ and $xH_s\le a+1/2$. Thus $c_s\ge(s-1)a-1/2$ and $c_s+x+s\ge(s-1)(a+1)$. Using $\sum_{j\ge1}j^{-2}<5/3$ in (4) gives
$$
 \frac{S}{\beta}\le E(K,a):=
 \frac56\frac{(a+1/2)(K+a)}{(K-1)(a-1/2)(a+1)}(1+z_0)(2+z_0).
 \tag{7}
$$
The elementary series bound follows, for example, from the first five terms plus $\int_5^\infty v^{-2}dv$. When $a\ge16$ and $K\ge a$, the three estimates $z_0\le1.1$, $(K+a)/(K-1)\le32/15$ and $(a+1/2)/[(a-1/2)(a+1)]\le16.5/(15.5\cdot17)$ imply $E<1$. When $K-1\ge100(a+1)$, use $z_0\le1/100$, $(K+a)/(K-1)\le101/100$ and the bound $5/9$ for the last rational factor at every $a\ge2$; again $E<1$. Hence any remaining case lies in $2\le a\le15$, $a<K\le1601$. The [rational checker](check_all_surpluses.py) first applies (7), then tests (4) or (6) at $\tau=1/2$ on the remaining 127 pairs. Each passes. Both tests, in the form $S/\beta$ and the left-hand side of (6), are nondecreasing up to that endpoint. This proves strict increase on the required half-interval.

## Surplus one

To apply (5) when $S$ exceeds $\beta$, cap the mean number of nonzero endpoints. Before weighting by $T/(1-h_1\theta)$, it is binomial with parameters $K$ and $p=1-\lambda_1=(m-1)x/[m(1+x)]$, conditional on being positive; crucially $p_{b,0}=\lambda_1$ for every birth. Given $n$, the support $A$ is a uniform $n$-subset. Couple successive sizes using the first $n$ indices of one random permutation, retaining previous labels and independently drawing the new label from its law given that it is nonzero. Under this coupling $T$ decreases and the positive last-row factor $1/(1-(K-n)\theta)$ decreases. Their product therefore has decreasing conditional mean in $n$. The one-variable covariance inequality proves
$$
  E_\nu n\le M(x):=\frac{Kp}{1-(1-p)^K}.
$$
The right side increases with $p$ since it equals $K/\sum_{i=0}^{K-1}(1-p)^i$. As $\theta\ge1/K$, convexity of $1/n$ also gives the terminal estimate in (5):
$$
 E_\nu\frac{K-n}{(m-1)(1-(K-n)\theta)}
  \ge \frac K{m-1}\left(\frac K{M(x)}-1\right).
$$
At any upper comparison point $x_0$ before the second pole a uniform lower bound for $Z'/Z$ on $(x_1,x_0]$ is therefore
$$
 \frac1{x_0-x_1}+\frac K{m-1}\left(\frac K{M(x_0)}-1\right)
       -M(x_0)\max\{0,S(x_0)-\beta(x_0)\}.\tag{8}
$$

For $K\ge100$ take $\tau\le3/5$. Then $x\le(8/5)/(K-1)$, $m-1=K+1$, and $c_s\ge s-1-3/5$, $c_s+x+s\ge2(s-1)+2/5$. The positive series $\sum_{j\ge1}[(j-3/5)(2j+2/5)]^{-1}$ is below $1.43$, by the first ten terms and the tail bound $\int_{10}^\infty[2(v-3/5)^2]^{-1}dv$. Formula (4) yields $S<1.48K$; also $\beta>0.60K$ and $1/(x-x_1)>1.63K$. Since $Kp\le Kx<5/3$ and $M\le Kp/(1-e^{-Kp})$, one has $M<25/12$ (the latter scalar function increases, and $e^{5/3}>5$). The terminal term in (8) exceeds $0.46K$. These bounds give $Z'/Z>[1.63+0.46-(25/12)(1.48-0.60)]K>0$.

For $2\le K<100$, the checker evaluates (8) or (6) exactly at $\tau=3/5$ if $K\ge4$, and at $\tau=2/3$ otherwise. All cases pass. The cutoff is also tested against (2). Together with the strict right-side inequality and $Z(x_1)=0$, this proves the unique simple crossing and the stated full classification.

Run `python check_all_surpluses.py` with the Python standard library. The [receipt](ALL_SURPLUS_RECEIPT.json) lists every pair needing the exact comparison beyond (7), the worst strict bound and the finite series remainder. It tests only the derived rational inequalities, rather than counting zeros numerically. The previous [low-rank continuous-parameter certificates](FINITE_RANK_UNIQUENESS.md) offer an independent verification on their ranks.
