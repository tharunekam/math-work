# Scalar cumulants on the harmonic parameter family

Write $x=m-k$, $y=n-k$, $M=\prod_{i=1}^k(x+i)$, $N=\prod_{i=1}^k(y+i)$. For each fixed positive integer $p$ let
$$
 P_{k,p}(x,y)=p[t^p]\log E\exp(tMN C_{k,m,n})
             =\frac{(MN)^p}{(p-1)!}\kappa_p(C_{k,m,n}).
$$
This is a symmetric polynomial with integer coefficients and separate degree at most $(k-1)p$ in $x$ and $y$. The coefficient signs in its bivariate Newton basis give a sufficient test for the scalar cumulant at all integer side sizes.

## Polynomial degree and exact integer recurrence

Substitute $MNt$ for $t$ in Wästlund's binomial-observable recurrence (equation (9) including its $d=0$ case), and multiply row entry $G_{i,d}$ by $M^d$. A term taking $d$ upward by one absorbs the factor $M$ from the substitution. A downward term gains the factor $M$. Put $a_{i,d}=M/(m-i+d)$ for $d>0$, $a_{i,0}=0$, and $b_i=N/(n-k+i)$. For coefficients of the scaled entries the result is the integer recursion
$$
 f_{i,d,p}=f_{i-1,d,p}+a_{i,d}f_{i-1,d-1,p}
 +(d+1)b_i f_{i,d+1,p-1}+d\,a_{i,d}b_i f_{i,d,p-1}.
$$
Use $f_{0,0,0}=1$, zero for impossible indices, increasing $i$, then decreasing $d$, then increasing $p$. Every $a$ and $b$ with nonzero prefactor is a product of $k-1$ linear factors in $x$ or $y$, respectively. In a path contributing to $f_{k,0,p}$, every upward step in $d$ pairs with a downward step. A horizontal term using $d a b$ spends one unit of $t$ degree and gains both factors. Therefore every monomial path weight has exactly $p$ factors of type $a$ and $p$ of type $b$. In particular $f_p=f_{k,0,p}$ has bidegree at most $((k-1)p,(k-1)p)$. The logarithmic recurrence
$$
 P_{k,p}=p f_p-\sum_{r=1}^{p-1}P_{k,r}f_{p-r}
$$
preserves integrality and the degree bound. Symmetry follows from transposition of the matrix on nonnegative integer $(x,y)$, hence identically by polynomial interpolation.

## Exact finite-order theorem

For every $2\le k\le 8$, $1\le p\le12$, and all integers $m,n\ge k$, $\kappa_p(C_{k,m,n})>0$. The case $k=1$ is an exponential random variable and has positive cumulants of every order.

The companion program `scalar_bivariate_newton.cpp` supplies an exhaustive integer certificate for the displayed finite ranges of $k,p$. For each pair, put $D=(k-1)p$. Evaluate the integer recurrence above on $0\le x,y\le D$; perform forward differences along each coordinate. The resulting entries $c_{a,b}=\Delta_x^a\Delta_y^b P_{k,p}(0,0)$ give the exact expansion
$$
 P_{k,p}(x,y)=\sum_{a,b=0}^D c_{a,b}\binom xa\binom yb.
$$
Across the 84 pairs $(k,p)$, all 95,452 coefficients are strictly positive. The code also checks coordinate-transposition symmetry before differencing and vanishing of all first-outside-degree differences on an extra grid line. Since the Newton basis functions are nonnegative at nonnegative integer arguments and $c_{0,0}>0$, the asserted theorem follows. The test does not establish arbitrary order or arbitrary $k$.

A separate one-coordinate program, `scalar_parameter.cpp`, uses the physical event-path recurrence with rational transition weights. It checked 47,142 strictly positive one-coordinate Newton coefficients for $2\le k\le10$, $k\le m\le k+5$, all $1\le p\le18$, and consequently all integer $n\ge k$ in those ranges.

## A different expansion on the same genuine curve fails

Set $v=1/n$ and normalize $X(v)=nC$. Its stage weights are $(1-(k-i)v)^{-1}$, so $X(0)=Z_k$ and $X'(0)=\sum_{i<k}Z_i$ under a common queue coupling. For $k=6,m=7$ the differentiated binomial recurrence gives
$$
 y^{-1}\left.\partial_v\log E e^{yX(v)}\right|_{v=0}
 =\frac{5}{128(5y-7)}-\frac{189}{64(3y-5)}
  -\frac5{y-2}-\frac{1155}{128(y-3)}.
$$
Its first negative Taylor coefficient is at $y^{27}$. In particular the order-28 scalar cumulant of $nC$ has negative first derivative in $v$ at zero. The univariate reciprocal-side Taylor-positivity approach therefore fails even though $P_{k,p}$ itself could have positive Newton coefficients. This obstruction is independently reproduced in `grouped-counterexample.py`.
