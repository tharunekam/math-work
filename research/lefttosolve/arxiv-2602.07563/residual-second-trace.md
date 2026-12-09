# All saturated second power traces are positive

Use the parent-thinning chain for the dimensionless residual $D$ in an $m$-by-$k$ full column matching, $1\le k\le m$. Write
$$
 \alpha_{s,h}=\frac{mh}{(m-s)(s+h)},\quad 1\le s<k,\quad 1\le h\le k-s .
$$
Then for every $k\ge2$ and $m\ge k$,
$$
 \operatorname{Var}D < \sum_{s,h}\alpha_{s,h}^2,\qquad
 \operatorname{Tr}(C^2)>0 .
$$
For $k=1$ both sides of the trace identity vanish. The second conclusion uses the saturated numerator trace identity $\,\operatorname{Tr}(C^r)=\sum\alpha_{s,h}^r-r[u^r]\log E e^{uD}$. This proves order two. The all-order premise for balanced zero-freeness remains open.

## Exact variance from the actual thinning probabilities

At $(s,q)$ let $A_s+B_s q$ be the conditional expected future reward. With $v_s=m/(m-s)$ for $s<k$, $B_0=0$, the chain's first-moment recurrence gives
$$
 A_s=A_{s-1}+\frac{s-1}{m}B_{s-1},\qquad
 (s+1)B_s=v_s+(s-1)B_{s-1},\qquad
 B_s=\frac{\sum_{j=1}^s jv_j}{s(s+1)} .
$$
These follow by substitution in the first-event equation, or simply linearity in the initial pending particles. Only $A_k$ is needed at $(k,0)$. No $v_k$ or $B_k$ is used in the square case.

Let $f_s$ and $g_s$ be the first and second falling-factorial moments of the pending population at entry into row $s$. During the independent exponential time of rate $s$ until the next original departure, each of the $q$ initial pending particles has its own rate-one clock. At the original departure the survivors are thinned with probability $(s-1)/s$, followed by an independent Bernoulli arrival of parameter $b_s=(s-1)/m$. Thus $f_k=g_k=0$ and
$$
 f_{s-1}=\frac{s-1}{s+1}f_s+b_s,\qquad
 g_{s-1}=\frac{(s-1)^2}{s(s+2)}g_s
      +\frac{2(s-1)^2}{m(s+1)}f_s,\qquad
 f_s=\frac{s(s+1)}m(H_k-H_s).
$$
Integrating the within-row binomial survival probabilities over time gives the occupation moments
$$
 I_s=E\int_{\{S=s\}}Q(t)\,dt=\frac{f_s}{s+1},\qquad
 J_s=E\int_{\{S=s\}}Q(t)^2\,dt=\frac{g_s}{s+2}+\frac{f_s}{s+1}.
$$

Let $\mu(s,q)=A_s+B_s q$. By the Markov property, accrued reward plus $\mu$ of the current state is the martingale of conditional expectations of $D$. Its predictable quadratic variation is the integral of the jump rates times the expected squared jump in $\mu$. All rates and rewards are finite in the reachable nonabsorbing states and there are finitely many jumps with finite second moments. A pending loss changes $\mu$ by $-B_s$. An original departure's conditional mean change is $-q(v_s-B_s)/s$, and its conditional variance is $B_{s-1}^2[q(s-1)/s^2+b_s(1-b_s)]$. Therefore
$$
 \operatorname{Var}D=
 \sum_{s=1}^{k-1}\left[
 B_s^2 I_s+\frac{s-1}{s}B_{s-1}^2 I_s
 +\frac{(v_s-B_s)^2}{s}J_s\right]
 +\sum_{s=1}^{k} b_s(1-b_s)B_{s-1}^2 . \tag{1}
$$
At the initial zero-pending row only its Bernoulli term contributes. Formula (1) retains the variance caused by changes in the visited set, as well as the holding-time variances.

## A uniform linear bound on the variance

Since $I_s=(s/m)(H_k-H_s)\le (s/k)\log(k/s)\le1/e$, and $b_s(1-b_s)\le1/4$, all the $B^2$ terms in (1), excluding its $J_s$ term, sum to at most $(2/e+1/4)\sum_{s<k}B_s^2<\sum_{s<k}B_s^2$. Write $v_j=1+j/(m-j)$ and use $j^2\le s(s+1)$ for $j\le s$. Then
$$
 0\le B_s\le\tfrac12+\sum_{j=1}^s\frac1{k-j},\qquad B_s\le v_s/2.
$$
If $N=k-1$ and $L_d=\sum_{j=d}^N1/j$, then $\sum_{d=1}^NL_d=N$ and $\sum_{d=1}^NL_d^2=2N-H_N$. Both follow by interchanging finite sums and counting $\min(j,l)$ in the double sum. Thus $\sum_{s<k} B_s^2\le13(k-1)/4$.

Write $d=k-s$. The initial pending count in row $s$ is at most $d$, hence $g_s\le(d-1)f_s$ and $J_s\le d f_s/(s+1)$. The remaining summand in (1) is at most
$$
 \frac{v_s^2}{s}\frac{d f_s}{s+1}
 =\frac{md}{(m-s)^2}(H_k-H_s)
 \le k\frac{H_k-H_s}{k-s},
$$
using that $m/(m-s)^2$ decreases for $m>s$. The identity $\sum_{s=0}^{k-1}(H_k-H_s)/(k-s)=H_k^{(2)}$ follows by summing $1/(aj)$ over $1\le a,j\le k$ with $a+j>k$. The complementary triangle sums to $\sum_{\ell=2}^k2H_{\ell-1}/\ell=H_k^2-H_k^{(2)}$. As $H_k^{(2)}<2$, (1) gives $\operatorname{Var}D<(21/4)k$.

On the other hand $v_s\ge1$ and summing by $t=s+h$ gives
$$
 \sum_{s,h}\alpha_{s,h}^2\ge
 \sum_{t=2}^k\frac{(t-1)(2t-1)}{6t}
 =\frac{k^2-2k+H_k}{6}.
$$
This is greater than $(21/4)k$ for $k\ge34$.

## Finite polynomial certificate, uniform in the long side

For each remaining $2\le k\le33$ set $x=m-k$, $P=\prod_{j=1}^{k-1}(m-j)$, $U_s=P/(m-s)$, $W_s=\sum_{j\le s} jU_j/[s(s+1)]$, with $W_0=0$. Thus $v_s=mU_s/P$ and $B_s=mW_s/P$. The scaled factorial moments $F_s=mf_s$, $G_s=m^2g_s$ are rational numbers independent of $m$, from their two recurrences. Multiplication by $P^2$ makes the gap in (1) polynomial in $x$. Its pole contribution is $\sum_{s<k}m^2U_s^2\sum_{h\le k-s}(h/(s+h))^2$. Its subtracted variance is
$$
 \begin{aligned}
 &\sum_{s=1}^k (s-1)(m-s+1)W_{s-1}^2\\
 &+\sum_{s<k}\left[
 \frac{m W_s^2F_s}{s+1}+
 \frac{m W_{s-1}^2(s-1)F_s}{s(s+1)}
 +(U_s-W_s)^2\left(\frac{G_s}{s(s+2)}+\frac{mF_s}{s(s+1)}\right)\right].
 \end{aligned}
$$
The [exact polynomial verifier](check-residual-second-trace.py) finds all 1,088 coefficients across these 32 polynomials strictly positive in the monomial basis, including every coefficient at degrees zero through $2k-2$. This covers every real $m\ge k$ on which the formulas are defined, rather than a sampled set of long sides. The verifier also compares 44 numerical specializations in exact rational arithmetic with the original order-two ghost recurrence, including square corners. Since $P>0$ on this range, the claimed gap is strictly positive.

## A true two-state obstruction to local domination

In the square take $v=(k-1,1)$ and $w=(k-2,2)$. The initial departure reaches $v$ with probability $p=(k-1)/k$. To reach $w$ it must first reach $v$, then have an original (rather than pending) departure, retain the old parent, and activate a new pending particle. Thus $q=\Pr(w\ {\rm visited})=(k-1)(k-2)^2/k^3$, and the two visit indicators have covariance $(1-p)q$. Both states have their actual holding scale $\alpha=1$. Holding times conditional on the jump choices are independent exponentials. For the projected reward retaining only these two states, its own pole-square budget minus its variance is
$$
 (1-p)^2+(1-q)^2-2(1-p)q.
$$
It equals $-6463/1048576$ at $k=16$. The genuine thinning dynamics therefore fail the scalar upper bound on this state subset, even with the actual scales. Compensation by the remaining states is essential to the full second-order result.
