# A complementary Laplace law with dimension-independent atom for every matching board

For integers $m,n\ge k\ge2$, write $R=mn/k$, $u=z/R$ and let $F(u)=\mathbb E\exp(u R C)$, where $C$ is the minimum cost of a size-$k$ matching. Set
$$
 A_i=\frac{ni}{k(n-k+i)}\quad(1\le i\le k),\qquad
 B_d=\frac{m(k-d)}{k(m-d)}\quad(1\le d<k),\qquad
 H_a(u)=(1-au)^{-1}.
$$
The reference product $J(u)=\prod_i H_{A_i}(u)\prod_d H_{B_d}(u)$ is invariant under exchanging $m,n$: it uses the sequence $qj/[k(q-k+j)]$ for $j<k$ once at each dimension $q$, and the single common value one at $j=k$. There is a nonnegative random variable $T$ such that
$$
 f(t)=\frac{F(t/(1+t))}{J(t/(1+t))}=\mathbb E e^{-tT},\qquad
 \Pr(T=0)=\frac{k!}{k^k}.
$$
The identity holds directly for real $t\ge0$ and as rational continuation wherever defined. $T$ is a positive mixture of sums of at most $2k-1$ independent exponential variables with means in $[0,1]$. The result is an ordinary mathematical proof based on the [kernel-verified physical queue](ALL_RANK_PHYSICAL_ZERO_FREE.md). The square specialization was known in the fleet; the dimension-independent atom below uses the whole terminal row.

## Match the two chains of upper bounds

When the queue is in row $i$ with $h$ live particles and $d=i-h$ deaths so far, its positive holding has scale
$$ c_{i,d}=\frac{mn(i-d)}{k(n-k+i)(m-d)}.$$
At fixed $i$, this is maximized at $d=0$, because $m\ge i$, and so is at most $A_i$. At fixed $d$, it is nondecreasing in $i$: the derivative of $(i-d)/(n-k+i)$ has the sign of $n-k+d$. Its maximum is $c_{k,d}=B_d$ when $1\le d<k$. Put the **first** positive holding in row $i$ in the slot with bound $A_i$. Every further positive holding in that row immediately follows a death, and is assigned the unique slot indexed by the total number $d$ of deaths at that instant. A global death number is never used twice. Such an extra holding has $d\ge1$ and $i-d\ge1$, hence $d<k$. Pad unused slots by scale zero. This pairs every path with the fixed $2k-1$ upper bounds, including histories that reach zero before a row horizon expires.

A paired scale $0\le a\le r\le1$ contributes the following ratio in the new variable:
$$
 \frac{H_a(t/(1+t))}{H_r(t/(1+t))}
 =\frac{1+(1-r)t}{1+(1-a)t}
 =\frac{1-r}{1-a}+\frac{r-a}{1-a}\frac1{1+(1-a)t}.
$$
For $a=r=1$ the ratio is one. Otherwise the last expression is the Laplace transform of a probability mixture of zero and an exponential of mean $1-a$. Conditional independent choices followed by the original path mixture give the law asserted above.

## Compute the atom exactly

First suppose $m>k$. The first holding of the last row is paired with $A_k=1$. If any earlier death has occurred, its scale is strictly below one, so its dual factor has no atom. Thus the only contributing histories have no deaths in the first $k-1$ rows. Their probability is $P_0=\prod_{i=1}^{k-1}((m-i)/m)$, since during such a row the departure rate is $m-i$ and the population is $i$.

Let $\ell$ be the number of deaths in the last row. Conditional on the prefix just described, its probability is
$$
 P_\ell=\frac{(k)_\ell}{(m)_\ell}\frac{m-k}{m-\ell}\quad(0\le\ell<k),
 \qquad P_k=\frac{k!}{(m)_k},
$$
with falling factorials. All visited slots attain their upper bound. If $\ell<k$, the unvisited slots are $B_{\ell+1},\ldots,B_{k-1}$ and contribute the atom multipliers $1-B_j=j(m-k)/[k(m-j)]$. For $\ell=k$ every slot is visited. Canceling the falling factorials gives the same formula in every case:
$$
 \Pr(T=0,\text{ final row deaths}=\ell)=
 \frac{k!}{k^k}\binom{k}{\ell}\left(\frac{k}{m}\right)^\ell
 \left(1-\frac{k}{m}\right)^{k-\ell}.
$$
The binomial theorem gives the claimed atom. Conditional on the atom, the number of final deaths is exactly binomial.

For $m=k$ all extra references $B_d$ equal one. An early first death in row $i=1$ leaves the first extra slot unvisited (its number can never be reused). If the first death occurs in row $2\le i<k$, its following positive hold in that row has scale $n(i-1)/[(k-1)(n-k+i)]<1$, because the difference of denominator and numerator is $(k-i)(n-k+1)>0$. In either case that slot kills the atom. Without early deaths the last row has no horizon and all $k$ particles die there; every slot attains its bound and its prefix probability is $k!/k^k$. This proves the boundary case directly. The argument also agrees with symmetry and with the square full-pole law.

## All-board angular zero budget

Let $v_u=\Re(1-u)/|1-u|$. For the true normalized numerator $P(u)$, at **every** pair of feasible dimensions,
$$
 \sum_{P(u)=0,\;|u|\le1} v_u^2
 \ \le\ \frac{16}{\log(5/2)}
 \left[\log(k^k/k!)+(2k-1)\log4\right].
$$
Zeros are counted with multiplicity. For every fixed $0<\eta\le1$, the sharper bound
$\sum_{v_u\ge\eta}v_u\le Ck\log(8/\eta)$ holds in the same disk. More generally $\sum v_u h(v_u)=O_h(k)$ for every nondecreasing continuous angular weight with $h(0)=0$ and finite Dini integral $\int_0^1 h(v)\,dv/v$. Thus a fixed nontangential cone at the first pole contains only $O(k)$ zeros, regardless of the aspect ratio or proximity to the pole. This improves the unweighted $O(k\log k)$ disk count on such cones and does not exclude individual zeros there.

Indeed $f(-3/4)\le4^{2k-1}$. Tilt $T$ by $e^{3T/4}$ and use the [positive-Laplace angular zero inequality](square-angular-zero-budget.md). For $|u|\le1$, $u\ne1$, put $w=(1-u)^{-1}$ and $\xi=w-1/4$. Then $\Re w\ge1/2$, $\Re\xi\ge(\Re w)/2$ and $|\xi|\le|w|$; zeros correspond with their multiplicities because the reference factors have no zeros or poles in this set. Thus $v_\xi\ge v_u/2$; the tilted atom is $(k!/k^k)/f(-3/4)$, and $\log(k^k/k!)\le k$. The square proof transfers with precisely the same constants.

There is no hidden numerator zero at $u=1$. All the natural normalized denominator factors are $1-c_{i,d}u$. Those not in the two reference chains have $i<k$ and $1\le d<i$, so $c_{i,d}<1$ even at saturation. With the normalization $P(0)=1$ we obtain the endpoint identity
$$
 P(1)=\frac{k!}{k^k}\prod_{i=1}^{k-1}\prod_{d=1}^{i-1}(1-c_{i,d})>0.
$$
It follows by letting $t\to+\infty$ in $F/J=P/\prod_{i<k,\,d>0}(1-c_{i,d}u)$ and using the atom formula. This counts zeros of the original unreduced natural numerator as well as of the transform away from its first pole.

The [exact checker](check_allboard_complement.py) tests the path law against the literal triangular equations, the atom at every possible final death count, and the endpoint product via an independent integer numerator. Its [receipt](ALL_BOARD_COMPLEMENT_RECEIPT.json) records bounds and coverage. The full zero-free conjecture remains open.
