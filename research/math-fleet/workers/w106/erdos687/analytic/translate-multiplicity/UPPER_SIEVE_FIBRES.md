# Many completely empty short windows forced by one long empty window

Fix $0<\epsilon<1$, write $H=\lfloor x^{1+\epsilon}\rfloor$, $P_u=\prod_{p\le u}p$, $Q=P_x$, and let $E_x(h)$ be the number of starts modulo $Q$ of length-$h$ intervals containing no integer coprime to $Q$. Endpoints are consecutive integer sites, with a start $b$ corresponding to $b+1,\ldots,b+h$. All logs are natural unless a base is specified. The following implications hold along any sequence on which $E_x(H)>0$.

| Shorter window length | Lower bound on its probability of being empty |
|---|---|
| $h=\lfloor\alpha x\log x\rfloor$ | $E_x(h)/Q\ge\exp[-(\lambda+o(1))x]$ for any fixed $0<\lambda<1$ with $2\alpha\log(1/\lambda)<\epsilon(1-\lambda)$ |
| $h=\lfloor\alpha x\log x/\log\log x\rfloor$, fixed $0<\alpha<\epsilon/2$ | $E_x(h)/Q\ge\exp[-(2\alpha/\epsilon+o(1))x\log\log x/\log x]$ |
| $h=\lfloor x\rfloor$ | $E_x(h)/Q\ge\exp[-(4/\epsilon+o(1))x(\log\log x)^2/(\log x)^2]$ |

These are necessary lower-tail consequences of a long gap. For example, an eventual upper bound strictly beating the leading constant in the exponent of the second line, for one such $\alpha$, would preclude a gap of length $H$ for all sufficiently large $x$. The available bounds here do not establish such a probability upper estimate. The last two lines distinguish the proportion of empty short windows from the existence of one such window.

## Sieve input and a finite counting inequality

Freeze a given empty length-$H$ start modulo $P_y$; write $S$ for the surviving offsets after primes through $y$. Let $F=\{p:y<p\le x\}$, $k=|F|$. Define $B_p=\max_a |S\cap (a\bmod p)|$. The tail classes of the original empty start cover $S$, so $|S|\le B=\sum_{p\in F}B_p$.

Banks, Ford and Tao, §2.3, apply the Montgomery–Vaughan upper-bound sieve to exactly these progressions. For $z=(H/\log H)^{1/2}\le y$ and $p>y$, their row estimate is $2(H/p)/\log(2H/p)$ for their interval convention. Including both endpoints of $[0,H]$ gives an upper bound for the $H$ sites here. Applying fewer frozen primes through $z$ only increases the bound. It follows uniformly for the cutoffs in the table, with $H/p\ge (1+o(1))x^\epsilon$, that
$$
 B\le \frac{(2+o(1))H}{\epsilon\log x}\sum_{y<p\le x}\frac1p.
$$
This row estimate and the extremal Jacobsthal interpretation are established results of the literature. The additional counting step below changes the length of the window and counts how many frozen profiles can be completed to empty windows. [Banks, Ford and Tao, p. 10](https://ford126.web.illinois.edu/wwwpapers/gaps-model.pdf#page=10)

For $h\le H$, consider the $H-h+1$ contiguous shorter windows inside the original gap. Each site belongs to at most $h$ of them. At least one shorter window therefore has at most
$$
 m\le h B/(H-h+1)
$$
survivors of the frozen classes. For that particular subwindow the frozen start is the original start plus its offset. If $m\le k$, fix any set of $m$ distinct tail primes. Assign those primes bijectively to the $m$ sites, and give each its assigned site's residue. For a prime $p$, the maximal number $M_p$ of residual sites having one residue modulo $p$ is at most $\lceil h/p\rceil$. Hence $pM_p\le h+p\le h+x$. Dividing the $m!$ labelled assignments by the maximum multiplicity $\prod M_p$, then choosing all unused tails arbitrarily, proves the finite inequality
$$
 \boxed{\quad E_x(h)/Q\ \ge\ P_y^{-1}\,m!/(h+x)^m.\quad}
$$
For $m=0$ the right side is $1/P_y$. Each residue tuple gives exactly one integer start modulo $Q$ by CRT, including intervals that cross the end of a period. A slightly sharper finite version chooses the assigned primes $U$ to minimise $\prod_{p\in U}pM_p$. If several short subwindows meet the condition and their starts are distinct modulo $P_y$, their bounds add.

Writing $m!\ge(m/e)^m$, the logarithmic cost of the free tail completion is at most $m\log(e(h+x)/m)$. This function increases for $m<h+x$, so an upper bound on $m$ can replace $m$ here.

## Removing the cost of residue collisions

For any subset $F'$ of the tail with $m\le \min F'$, compare the actual incidence pattern to the model in which the $m$ sites have different residues at every prime in $F'$. Condition on all rows except one. If zero sites still need covering, success has probability one. If one site needs covering, success has probability $1/p$. If two or more need covering, an injective row cannot finish the cover. Thus replacing an actual row by an injective row weakly decreases the probability of covering the whole set, regardless of the other rows. Iterating gives a universal lower bound by the collision-free model. The other tail primes can be left unrestricted. When all the actual rows are injective there is equality for the selected primes. Distinct sites $1,\dots,m$ realise equality.

In the injective model count the outcome in which exactly $m$ primes hit sites, and each site is hit exactly once. For $p\in F'$ the $m$ site residues are equally likely and distinct. With $k'=|F'|\ge m$ this gives
$$
 m!\sum_{\substack{U\subseteq F'\\|U|=m}}\prod_{p\in U}p^{-1}
       \prod_{p\in F'\setminus U}(1-m/p)
 \ \ge\ (k')_m x^{-m}\prod_{p\in F'}(1-m/p).
$$
Here $(k')_m=k'!/(k'-m)!$. For $F'=(cx,x]\cap\mathbb P$ with fixed $0<c<1$ and $m\le k'$, all primes eventually exceed $2m$. The logarithm of the last product is bounded below by $-2m\sum_{p\in F'}1/p=-O_c(m/\log x)$. Also $(k')_m\ge(k'/e)^m$ because the geometric mean of the $m$ largest integers through $k'$ is at least the geometric mean of all of them. Since $k'\sim(1-c)x/\log x$, the completion probability is at least $\exp[-m(\log\log x+O_c(1))]$. This holds for every residual configuration. The extra factor $1/P_y$ gives its full-period probability.

## Derivation of the three rates

For $y=\lambda x$, partial summation and the prime number theorem give
$$
 \sum_{\lambda x<p\le x}\!1/p=(\log(1/\lambda)+o(1))/\log x,
 \qquad k=(1-\lambda+o(1))x/\log x .
$$
The prime number theorem with its classical remainder suffices for the displayed reciprocal sum; equivalently partition the fixed ratio interval into sufficiently short geometric pieces and use the uniform prime number theorem there. Thus $m\le (2\alpha\log(1/\lambda)/\epsilon+o(1))x/\log x<k$. Since $m\le k$, the completion cost is $O(x\log\log x/\log x)=o(x)$, and $\log P_y=(\lambda+o(1))x$. This proves the first line. As $\lambda\to1$, the largest attainable coefficient $\alpha$ in this test tends to $\epsilon/2$. For smaller $\alpha$, the criterion allows smaller $\lambda$, hence a larger forced proportion.

For $y=x/(\log x)^a$, fixed $a>0$, partial summation and the prime number theorem give $k\sim x/\log x$, $\log P_y\sim x/(\log x)^a$, and
$$
 \sum_{y<p\le x}1/p=(a+o(1))\log\log x/\log x.
$$
For the last estimate the integral main term is $\log(\log x/\log y)\sim a\log\log x/\log x$; the endpoint errors are $o(1/\log x)$, and relative errors in the integral are $o(1)$ uniformly for $y\le t\le x$.

Use $a=1$ in the second line, so $m\le (2\alpha/\epsilon+o(1))x/\log x$. Choose any constant $0<c<1-2\alpha/\epsilon$. The selected primes greater than $cx$ are all tail primes for large $x$, and their number eventually exceeds $m$. The injective comparison therefore costs at most $(2\alpha/\epsilon+o(1))x\log\log x/\log x$ in the logarithm. The frozen cost $\log P_y$ has smaller order. For the last line use $a=2$, giving $m\le(4/\epsilon+o(1))x\log\log x/(\log x)^2$. The selected primes greater than $x/2$ suffice. The logarithmic loss in the comparison is now at most $(4/\epsilon+o(1))x(\log\log x)^2/(\log x)^2$, and the frozen cost is again lower order. All three cutoffs eventually exceed $(H/\log H)^{1/2}$.

## A shorter-scale tail hypothesis sufficient for every subquadratic power bound

A concrete unproved hypothesis is the existence of constants $c>0$ and $\alpha_0>0$ such that for every fixed $0<\alpha<\alpha_0$, eventually
$$
 E_x(\lfloor \alpha x\log x\rfloor)/P_x\le \exp(-c\alpha x).
$$
The exact mean number of coprime sites at this length is $h\phi(P_x)/P_x\sim e^{-\gamma}\alpha x$. An independent-site model would give a rate proportional to that mean. Coprime sites in the actual primorial are correlated, so the displayed bound is an additional hypothesis. It concerns frequencies at fixed multiples of $x\log x$ and contains no supposition about a longer gap.

More generally let $T(\alpha)>0$ be any eventual exponential upper rate at this shorter length, i.e. assume the same bound with exponent $-T(\alpha)x$. For each fixed $0<\epsilon<1$, it suffices to find $\lambda,\alpha>0$ with $\lambda<\min(1,T(\alpha))$ and
$$
 2\alpha\log(1/\lambda)<\epsilon(1-\lambda).
$$
If there were arbitrarily large $x$ with an empty $H$ window, the first line of the table would give a lower probability $\exp[-(\lambda+o(1))x]$ at the same shorter length, contradicting $T(\alpha)>\lambda$. A single rate function suffices for every $\epsilon$ whenever
$$
 \liminf_{\alpha\downarrow0}\alpha\max(0,\log(1/T(\alpha)))=0.
$$
Indeed there are then arbitrarily small $\alpha$ with $\lambda=\exp[-\epsilon/(4\alpha)]<\min(1/2,T(\alpha))$. The displayed parameter inequality follows since its left side equals $\epsilon/2$. The concrete rate $T(\alpha)=c\alpha$ is an instance.

For catalog child R5.H2.R1.H2, take $\epsilon=1/k$ for each fixed natural $k\ge2$. A violation $y^k>x^{k+1}$ covers all of the first $H$ sites because $y>x^{1+1/k}$. Any assignment of one site residue to each prime corresponds by CRT to a start modulo $P_x$. The absence of a covered interval of this length eventually rules out every such violation, with the threshold in $x$ allowed to depend on $k$ as the child requires.

## Full-length weighted count and the registered minor-arc sublevel

For an arbitrary start, put weights $0\le w_i\le1$ on a fixed interval of $H$ consecutive offsets. For two starts in the same class modulo $P_y$, the frozen sifted weight agrees. Removing one tail row decreases that weight by at most $B_p$. Therefore any two fully sifted weights in this class differ by at most $B$, with no factor of two: every value lies in the same interval of width $B$.

Take $y=x^{1-\kappa}$, $0<\kappa<(1-\epsilon)/2$. Then $y\ge(H/\log H)^{1/2}$ eventually, and the reciprocal tail sum tends to $\log(1/(1-\kappa))$. For any fixed tolerance $\delta>0$, $\kappa>0$ can be chosen small enough, depending on $\delta,\epsilon$, so every one of the $Q/P_y$ shifts in a frozen class changes any such weighted sifted count by at most $\delta H/\log x$.

For the precise catalog transform take $L=\lfloor\lceil x^{1+\epsilon}\rceil/2\rfloor$, $D=\lfloor L/(\lfloor\log_2 L\rfloor+1)\rfloor$, $H'=2L-1$, and weights $w_i=1-|i-L|/L$ on $1\le i\le 2L-1$. Let $X_w(M)=\sum_i w_i\mathbf1_{(M+i,Q)=1}$, $V=\phi(Q)/Q$. By the Ramanujan expansion of the coprimality indicator, the catalog minor-arc sum is exactly $T(M)=X_w(M)/V-L-J(M)$, where $J$ is the sum over $1<d\le D$. The triangle convolution $|\sum_{u<L} e(ru/d)|^2/L$ has coefficient $1-|t|/L$ at difference $t$, giving the catalog centre $M+L$. Its existing canonical major-arc estimate is $|J(M)|\le 3D^2/(4L)=o(L)$. Since $V\log x\to e^{-\gamma}$, the preceding width estimate transfers as follows. For any fixed $0<\theta,\epsilon<1$ choose $\kappa>0$ small enough that uniform variation of $X_w/V$ throughout a frozen class is at most $\theta L/8$; the variation of $J$ is eventually $<\theta L/8$. Therefore
$$
 T(M_0)<-3\theta L/4
 \ \Longrightarrow\quad
  T(M)<-\theta L/2\quad\text{for every }M\equiv M_0\pmod{P_y}.
$$
The same argument transfers from $-\theta L$ to $-3\theta L/4$. With $A$ the initial sublevel, the relaxed sublevel thus has cardinality at least $|A\bmod P_y|Q/P_y$. In particular one point implies at least $Q\exp[-(1+o(1))x^{1-\kappa}]$ relaxed points. This is stronger than a fixed power $Q^c$ for $c<1$. The exact H2 target requires $Q/\sqrt L$, which this lower bound would give if the initial sublevel occupies at least $P_y/\sqrt L$ distinct frozen classes. A cardinality assumption $|A|\ge Q^\eta$ by itself supplies no such projection bound for general sets, because one class already has $Q^{1-o(1)}$ elements. No projection bound of the required size is proved here.

One can take the explicit power saving $\kappa=\theta\epsilon/1000$ for the Fourier implication, including $\epsilon$ arbitrarily close to 1. Use the canonical Selberg bound $N/\log z+4z^6$ with $z=\lfloor x^{\epsilon/12}\rfloor$ on each progression of $N\le H'/p+1$ sites. For every prime $q\le z$, the prime $p>y$ is invertible modulo $q$, so a frozen congruence forbids one residue of the progression index. CRT turns these forbidden index residues into the multiples of $q$ after a common translation. Since $H'/p\ge(1+o(1))x^\epsilon$ and $z^6\le x^{\epsilon/2}$, each row contains at most $13H'/(\epsilon p\log x)$ survivors for all sufficiently large $x$ depending on $\epsilon$. Here $z<y$ follows from $\kappa<1/1000$ and requires no cutoff at $\sqrt H$. Mertens gives $\sum_{y<p\le x}1/p \le 2\kappa$ eventually, since its limit $-\log(1-\kappa)$ is less than $2\kappa$. Also $V^{-1}\le 2\log x$ eventually. Hence the normalised weighted difference is at most $(104\kappa/\epsilon)L<\theta L/8$, where $H'<2L$. This proves the explicit choice and combines with the major-arc error as above. [Canonical Selberg lemma](https://github.com/lefttosolve2/open-math-agents/blob/dd6ddf0a43d7f68e563e0c11941fe4f291a36b96/reductions/Erdos687.erdos_687.parts.iii.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean#L375)

The canonical accepted H1 has the weaker stated lower bound $Q^{c_1\theta\epsilon}$. Its proof unfreezes one pigeonhole-selected bucket of primes between $x/4$ and $x$. The bound above instead controls all prime coordinates between $x^{1-\kappa}$ and $x$ uniformly, using the published progression estimate. This note identifies a stronger numerical lower bound and the remaining projection condition, and makes no assertion of research priority. [Canonical major-arc bound in the W106 reduction](https://github.com/lefttosolve2/open-math-agents/blob/dd6ddf0a43d7f68e563e0c11941fe4f291a36b96/reductions/Erdos687.erdos_687.parts.iii.R1.H2.R1.H2.R1.lean#L879)
