# Independent audit of the largest-prime gap in the middle order

**Verdict.** For odd $k\ge3$, primes $p<q<r$ and a solution $n=p^4q^9r^2$ of $k\sigma(n)=(k+1)n+k-1$, the proof establishes $r/q^2>8/5$. Along every sequence of such solutions with $p\to\infty$, the lower limit of $r/q^2$ is at least $\alpha^2\sqrt{1+\alpha}$, where $\alpha>1$ solves $\alpha^{12}=1+\alpha$. The estimate leaves larger $r$ possible. [Reviewed manuscript](../mccranie-residual-review-20261203/middle-order-largest-prime-gap.md)

| Input | SHA-256 |
| --- | --- |
| Largest-prime gap | ae91c52d85b1aa136d05f56f7173f231ea2f7202fbd2a1b717119b7097cb7dc6 |
| Middle four-two remainder | 5cdcdae0c1dd3ff59e72502ab0a4b93e1714c365fd1c4c35f2cb1914d56f4c62 |
| Middle-order delta | ec2984bca2f41e80aeab5e1f36202cccd75b23274d6cee289100380619f55ef4 |
| Near-diagonal exclusion | b490f8ac973b0a5f9e7cf56a7630d224f4931a50cc1e17106794494ab0518663 |

Write $R=r/q^2$, $x=q/p$, $N=k+1$, and $F=1+p+\cdots+p^4$. From $\ell=pq-N(p+q-1)>0$ one has $q/N>1+x-1/p>2$, since $q-p\ge2$. The previous Euler bound gives $R^2>g x^4 q/N\ge x^4q/N$. Thus $R^2>2x^4$ and $R^2>x^4(1+x-1/p)$. All quantities used in taking reciprocals or square roots are positive. [Remainder reduction](https://github.com/tharunekam/math-work/blob/0b88f52e5d78e67a6ea6da6d924619e905252e60/research/math-fleet/workers/w07/runs/w07-20261203-math-notes-4142c93325fb-a1/research-resume/mccranie-euler-exponent/middle-four-two-remainder.md) · [Defect identities](../mccranie-residual-review-20261203/middle-order-delta.md)

Multiplying $0<G<kqF/r^2+2/q$ by $(p-1)/p^4$ gives $0<E<kqp/r^2+2/p^4$, since $(p-1)F=p^5-1$ and $p-1<q$. The inequality $r^2>2q^8/p^4$ and $k<q/2$ bound the first term by $p^5/(4q^6)<1/(4p)$. The second is below $1/(12p)$ for $p\ge5$. Consequently $d-E>1-1/(3p)>0$, using integrality and positivity of $d$. The exact defect identity and $k<pq/(p+q)$ now yield

$$R=(d-E)p^4/(kq^3)>(1-1/(3p))(1+x)/x^4.$$

When $x\ge50/47$, the exact squared margin is $2(50/47)^4-(8/5)^2=200416/121992025>0$. Otherwise the earlier integer-gap argument excludes $q-p=2$. Since $q-p$ is even, $4/p\le x-1<3/47$ forces $p>188/3$, hence $p\ge63$. The factor $1-1/(3p)$ is at least $188/189$, and $x^{-4}+x^{-3}$ decreases strictly for $x>0$. The resulting lower bound $473329057/295312500$ exceeds $8/5$ by $829057/295312500$. These calculations cover the splitting point in the first branch. [Gap prerequisite and its independent audit](../mccranie-near-diagonal-independent/review.md)

For finite $\liminf R$, pass first to a subsequence tending to this value. The bound $R^2>2x^4$ bounds $x$ there. Extract a further subsequence tending to some $c\ge1$, retaining the same limit for $R$. Since $p\to\infty$, the limiting inequalities give the maximum of $c^2\sqrt{1+c}$ and $(1+c)/c^4$ as a lower bound. On $[1,\infty)$ the former increases strictly and the latter decreases strictly, starting at $\sqrt2$ and $2$ respectively. Their unique crossing is the minimum of the maximum. Squaring their equality between positive quantities gives $c^{12}=1+c$. An infinite lower limit satisfies the bound directly. Numerical evaluation gives $1.62012874007\ldots$ and plays no role in the proof. This is a mathematical audit of this exponent pattern and ordering.
