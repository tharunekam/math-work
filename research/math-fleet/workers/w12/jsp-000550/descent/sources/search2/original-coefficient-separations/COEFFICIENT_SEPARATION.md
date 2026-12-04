# Prime divisors of the normalized numerator and the two separations

Let $M(m,k)\mid M(n,k)$ for disjoint blocks with $m\ge n+k\ge k\ge2$, and let $b/a=P_k(m)/P_k(n)>1$ be reduced. Write $\Delta=m-n, H=m+n+k+1$ and $L(k)=(\log k)^{3/2}/\sqrt{\log\log k}$ at large $k$. We use the frozen prime-support range, the prime-power separation inequalities, and the two-diagonal defect budget listed in DEPENDENCIES.sha256.

## An exclusion at every height for sparse numerators

Fix $0<\eta\le1/2$. Suppose $D=\Delta$ or $D=H$ has a **prime-power divisor** at least $D^{1/2+\eta}$. For all sufficiently large $k$,
\[
       \log b\gg_\eta L(k),
       \qquad \omega(b)\gg_\eta
                   \sqrt{\log k/\log\log k}.                            \tag{1}
\]
In particular, for fixed $s$ and $\eta$ there are only finitely many qualifying triples across *all* starts, lengths and heights if $b$ has at most $s$ distinct prime bases. This gives no numerical list for the finite set.

The prime-power separation inequalities, applied to the full prime power of that base in $D$, give $D^{2\eta}<2k^2b^2$. Indeed in the difference case the loss is $(k+1)b\,p^{\lfloor\log_p(k-1)\rfloor}p^{v_p(b-a)}<(k+1)(k-1)b^2$. For the sum it is bounded by $2(k-1)b^2$. Also $m<(k+1)bD$ in either case. Thus
\[
      \log m < (1+1/\eta)(\log b+\log(2k))+\log 2 .
\]
The prime-support theorem requires $\log m>d L(k)$ at every sufficiently large $k$, giving the first inequality of (1). Each full prime-power factor of $b$ is at most $k$ because $b\mid\lambda_k/k$, $\lambda_k=\operatorname{lcm}(1,\ldots,k)$. Hence $\log b\le\omega(b)\log k$, giving the second. For bounded $k$ the displayed height bound is finite since $b\le\lambda_k/k$, proving the finiteness assertion. The same conclusion applies when the integer
\[
 \lambda_k/\operatorname{lcm}(k,\gcd(\lambda_k,\operatorname{lcm}(\Delta,H)))
\]
has at most $s$ distinct prime divisors, because the two-diagonal budget proves that $b$ divides it.

## A completely excluded small-numerator family

Under **equality of the LCMs**, the following conditions are incompatible at every positive length:
\[
                    \Delta\ \text{prime},\qquad b\le65.                 \tag{2}
\]
More generally (2) also holds with the primality condition replaced by: $\Delta\mid n+i$ for some $1\le i\le k$ and $\gcd(\Delta,(i-1)!(k-i)!)=1$. In this latter family $\Delta$ may be composite.

To see this, suppose first that the entire $\Delta$ divides $A_i=n+i$ and put $t=A_i/\Delta$. For every prime divisor $p\mid\Delta$, the other earlier entries are units at $p$ under the stated coprimality. The ratio of these other aligned later and earlier entries is therefore a unit congruent to 1 modulo the full $p$-power in $\Delta$. Using the exact product ratio, this is
\[
          \frac{bt}{a(t+1)}
             =\prod_{j\ne i}\left(1+\frac{\Delta}{n+j}\right).
\]
It follows by cross-multiplication that $\Delta\mid (b-a)t-a$. The right side is strictly positive since the product on the right exceeds one. To bound it, write $\alpha=(b/a)^{1/k}$. The extreme aligned ratios give $n+1\le \Delta/(\alpha-1)$. Hence
\[
 \begin{aligned}
 (b-a)t-a
 &\le (b-a)/(\alpha-1)-a+(b-a)(k-1)/\Delta\\
 &= a\sum_{r=1}^{k-1}\alpha^r+(b-a)(k-1)/\Delta
 < (k-1)b+(b-a)< kb .
 \end{aligned}
\]
Thus $\Delta<kb$. If $\Delta$ is prime and divides no earlier entry, every aligned local ratio is 1 modulo $\Delta$, yielding $\Delta\mid b-a$ and the same bound. If $\Delta$ is prime and does divide an earlier entry, the previous argument applies since $\Delta\ge k$. In every case equality of LCMs would imply $\Delta>65k+1$ by the previously certified separation theorem, contradicting $b\le65$. The singleton length has no equal pair.

For the other separation the archived inequality is particularly short. A prime $H$ forces $H<2b$, whereas a true collision satisfies $m>24000k$ and $H>m$. Consequently a prime $H$ excludes every normalized numerator $b\le12000k$ at every height. The numerical separation and location constants in this section are invoked only for **LCM equality**; the asymptotic argument in the previous section uses one-way divisibility alone.
