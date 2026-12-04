# A unique simple zero for high-aspect saturated boards

Let $3\le k<m$ be integers and normalize $u=z/m$ for the $m\times k$ assignment problem. Set $K=k-1$, $a=m-k$, and
\[
 u_1=1+\frac{a}{m(k-1)},\qquad u_2=1+\frac{a+1}{m(k-2)} .
\]
The [saturated-pole theorem](SATURATED_FIRST_ZERO.md) puts a real numerator zero between these first two residual poles and computes their positive normalized leading coefficients. Under the sufficient condition
\[
                         m\ge100000 k^2
\]
there is **exactly one zero in the interval, counted with multiplicity**. If $m/k^2\to\infty$, including fixed ranks, its displacement satisfies the uniform equivalent
\[
 r_{m,k}-u_1\sim u_1
 \left(\frac{k-1}{m(m-k)}\right)^{k-1}\prod_{s=2}^{k}(m-s).
\]
In particular, for any fixed $k\ge3$ this is asymptotic to $\tfrac{k}{k-1}((k-1)/m)^{k-1}$. This gives an asymptotic distance from the pole itself, much smaller than the spacing to the next pole. The numerical constant in the sufficient condition is deliberately loose.

## Independent intervals in the residual transform

Let $R(u)=(1-u)^k F(mu)$ be the residual transform. Start from the [conditional spacings description](../saturated-spacing-residual.md). In operational time the successive spacings $Y_s$, with $s$ original particles remaining, are independent exponentials of rate $s$. Write
\[
 \theta=\frac{mu}{m-1}-1,\quad x=m(u-1),\quad
 a_s=\frac{s+x}{m-s}=\theta+\frac{(s-1)(1+\theta)}{m-s},\quad
 \lambda_s=\frac{us}{x+s}.
\]
A birth with $b$ original particles remaining, $1\le b\le K$, has conditional exponential moment
\[
 1+\sum_{s=1}^{b}\lambda_s
  \exp\!\left(\sum_{h=s+1}^b a_hY_h\right)(e^{a_sY_s}-1).
\]
Indeed the survival-integral contribution on stage $s$ has prefactor $us/(m-s)$, and the conditional survival times $e^{ut}$ accumulates exponent $a_s$ per unit of operational time. Integrating the exponential over that spacing gives the asserted term. These birth variables are independent conditional on the spacings. With $p_{b,b}=1-\lambda_b$, $p_{b,0}=\lambda_1$, and $p_{b,j}=\lambda_{j+1}-\lambda_j$ for $1\le j<b$, telescoping rewrites the conditional row moment as
\[
 \sum_{j=0}^b p_{b,j}\exp\!\left(\sum_{s=j+1}^{b}a_sY_s\right).
\]
For real $u>1$ these weights are positive with sum one, since $0<\lambda_1\le\cdots\le\lambda_b<1$. For an endpoint choice $J=(j_b)_{b=1}^K$, write $h_s=\#\{b:j_b<s\le b\}$, $P_J=\prod_b p_{b,j_b}$, and
\[
 T_J=\prod_{s=1}^K (1-a_s h_s/s)^{-1},\qquad R(u)=\sum_J P_J T_J. \tag{1}
\]
Integrating the conditional exponentials justifies $1$ first for $1<u<u_1$, where all denominators are positive. Both sides are rational, so it also applies by continuation wherever the displayed factors are finite. In particular the proof never integrates an exponentially divergent last spacing outside that initial interval.

## Uniform comparison with one

In the $\theta$ plane the first two poles are $t_1=1/K$ and $t_2=1/(K-1)$. Put $\rho=(t_2-t_1)/4=1/[4K(K-1)]$. Let $E$ be the two circles of radius $\rho$ about the poles together with the real segment from $t_1+\rho$ to $t_2-\rho$. We prove
\[
 \sup_E |R-1|\le e^{12141\eta}-1,\qquad \eta=k^2/m.\tag{2}
\]
All numerical bounds below use $m\ge100000k^2$.

On $E$, and on each vertical segment joining a point of $E$ to its real part, $t=\Re\theta\ge3/(4K)$, $|\theta|\le 9/[8(K-1)]$, $|\Im\theta|\le\rho$, and $|u|\le17/8$. Let $d_s=x+s=(m-1)\theta+s-1$. Then $|d_s|\ge m/(2K)$ for $s\ge1$, $|x|\ge m/(3K)$, and $|x|/|d_s|\le2$. For the last inequality use $|x|\le(m-1)(t+\rho)+1$, $\rho/t\le1/[3(K-1)]$. For $j<b$, the nonconstant weights are $u/d_1$ or $ux/(d_jd_{j+1})$. Hence
\[
 |p_{b,j}|\le9K/m,\qquad |p'_{b,j}|\le 9K |p_{b,j}|,
\]
where the derivative is in $\theta$. The logarithmic derivative bound follows by adding the absolute logarithmic derivatives of $u,x,d_j,d_{j+1}$, bounded by $1,3K,2K,2K$. Consequently every nonconstant weight differs from its nonnegative value at $t$ by at most $81K^2\rho/m\le41/m$. The constant weight has difference at most $41b/m$ since the weights sum to one. Thus, for $A_b=\sum_{j=0}^b|p_{b,j}|$,
\[
 1\le A_b\le1+82 b/m,\qquad \sum_b(A_b-1)\le41\eta.\tag{3}
\]

Write $v_s=(5/2)|a_s|/s$ and $V_{b,j}=\sum_{s=j+1}^b v_s$. For $s\ge2$, the geometric factor has $|a_s|h_s/s<3/5$, since $h_s\le K-s+1$ and
\[
 |a_s|/s\le 9/[8(K-1)s]+17/[8(m-K)].
\]
The same $3/5$ bound holds at $s=1$ if $h_1\le(K-1)/2$. In that case expanding the geometric series and using $(1-y)^{-1}\le e^{5y/2}$ for $0\le y\le3/5$ gives $|T_J-1|\le e^{V}-1$ with $V=\sum_b V_{b,j_b}$. For arbitrary $h\le K$ the first factor satisfies $|1-h\theta|^{-1}\le4K$ on $E$. For $h=K,K-1$ its pole is at distance at least $\rho$, so $h\rho\ge1/(4K)$. For $h\le K-2$, use $1-h(t_2+\rho)\ge3/[4(K-1)]$. In the exceptional case $h_1>(K-1)/2$ this bounds $|T_J-1|\le (4K+1)e^V\le9h_1 e^V$. Both cases yield
\[
 |T_J-1|\le e^V-1+9h_1e^V.\tag{4}
\]

Uniformly $e^{V_{b,j}}\le100$. Indeed $H_K/(K-1)\le3/2$ for $K\ge2$, and $V_{b,j}\le(5/2)(9H_K/[8(K-1)]+17K/[8(m-K)])<\log100$. Also $e^{V_{b,j}}-1\le100V_{b,j}$. Interchanging the finite sums and counting $s$ eligible endpoints $j<s$ in each of the $K-s+1$ rows $b\ge s$ gives
\[
 \sum_b\sum_{j<b}|p_{b,j}| V_{b,j}
 \le \frac{9K}{m}\sum_{s=1}^K (K-s+1)s v_s\le40\eta.
\]
For the last bound, after removing $5/2$ the sum is at most
$9K(K+1)/[16(K-1)]+17K^2(K+1)/[16(m-K)]< (16/9)K$ for $K\ge2$. Put $U_b=\sum_j |p_{b,j}|e^{V_{b,j}}\ge A_b$. Equations $3$ and the last estimate imply $\prod_b U_b\le e^{4041\eta}$. The troublesome last-row occupancy is explicitly counted:
\[
 \sum_J |P_J|h_1e^V
 =\sum_b |p_{b,0}|e^{V_{b,0}}\prod_{c\ne b}U_c
 \le 900\eta e^{4041\eta}.
\]
Finally $\sum_J P_J=1$, while $\prod_b A_b\ge1$. Summing $4$ proves $2$ by
\[
 |R-1|\le (e^{4041\eta}-1)+8100\eta e^{4041\eta}\le e^{12141\eta}-1.
\]

## Localization and displacement

The bound $2$ is strictly below one. The only poles in the two enclosed disks are their simple centers. In fact the estimates for $s\ge2$ hold on the entire disks, and for $s=1$ all other pole candidates are $1/h\ge1/(K-2)$ when they exist. The auxiliary weight denominators have positive real part there. Positive, nonzero principal coefficients for the two poles follow from the saturated-pole theorem. By the argument principle on each circle, $R$ has exactly one zero in each disk, counted with multiplicity. On the real line, $R$ is positive at each right-hand boundary and tends to negative infinity immediately to the right of each pole. Each of these two zeros is therefore real and strictly to the right of its own pole. On the real segment between the disks $2$ gives $R>0$. This settles uniqueness and simplicity in the full open interval, where the original denominator and the Gamma multiplier are nonzero.

Write $A_1=\lim_{u\to u_1}(1-u/u_1)R(u)>0$ and $B(u)=R(u)-A_1/(1-u/u_1)$. Let $d=(m-1)\rho/m$ be the corresponding circle radius in $u$. Cauchy's residue bound applied to $R-1$ gives $u_1 A_1/d\le\epsilon=e^{12141\eta}-1$. Hence $|B-1|\le2\epsilon$ on and inside the first circle. The zero satisfies $r_{m,k}-u_1=u_1 A_1/B(r_{m,k})$. Substituting the exact positive value of $A_1$ yields the claimed uniform equivalent when $\eta\to0$.
