# A finite Euler-product test at a power-shortened prime cutoff

Let $B_p$ be independent Bernoulli variables of mean $1/p$, indexed by primes, and set
\[
 w(t)=\log(t/(t-1)),\quad Y=\sum_p B_pw(p),\quad Y_P=\sum_{p\le P}B_pw(p),\quad \mu=\operatorname{Law}(Y).
\]
Fix $y>0$, $30/43<\alpha<1$, $Z=1/h$ and $P=Z^\alpha$. For each finite $L\ge0$ the following conditions are equivalent.

1. The CDF of $Y$ has ordinary derivative $L$ at $y$.
2. For every fixed bounded interval $I$ of positive length,
\[
 h^{-1}\Pr(Y_P\in y+hI)\longrightarrow L|I|. \tag{1}
\]

Intervals with rational endpoints suffice, in any fixed endpoint convention. In totient coordinates $y=-\log x$ for $0<x<1$, and $L=x F'(x)$. The law of $Y_P$ is a finite sum over squarefree $d\mid\prod_{p\le P}p$. Its atoms are at $-\log(\varphi(d)/d)$ with weights $\prod_{p\le P}(1-1/p)/\varphi(d)$.

The point of the converse is sufficiency at the shorter power cutoff without assuming any upper density bound for the full law. The argument uses the uniform prime number theorem on intervals of length $Q^{17/30+\epsilon}$ in $[Q,2Q]$ (Guth–Maynard), the Chebyshev upper bound, the Brun–Titchmarsh interval upper bound and Mertens' prime harmonic sum. The prime deletion and smoothing calculation adapts the earlier w28 note “Conditional law of marked primes in a terminal range,” dated December 4, 2026.

## The prime kernel

Set $S=Z/(\log Z)^2$, $A=(P,S]$, $\lambda=\log(1/\alpha)$. For $P<T\le S$ and $0\le b\le C/T$ put
\[
 V_{P,T,b}(I)=\sum_{P<p\le T}(p-1)^{-1}\mu(y+hI-b-w(p)),\qquad m_{P,T}=\sum_{P<p\le T}(p-1)^{-1}.
\]
Use
\[
 D(t)=\frac{\mu([y-t,y+t])}{2t},\qquad D_*=\sup_{t\ge 2h}D(t).
\]
Here $D_*$ may grow with $Z$. For fixed $I,C$, uniformly in $P<T\le S$, one has
\[
 \frac{V_{P,T,b}(I)}{h|I|}\le [2m_{P,T}+o(1)]D_* . \tag{2}
\]
With bounded $D$ and $L$ fixed, set $H_-=\limsup_{t\downarrow0}|\mu([y-t,y])/t-L|$. Then
\[
 \left|\frac{V_{P,T,b}(I)}{h|I|}-Lm_{P,T}\right|
 \le (H_-+o(1))m_{P,T}+o(1). \tag{3}
\]
Schoenberg's continuity theorem for $\mu$ removes endpoint issues in intersections with the full law.

Write $u=y-v-b$ for $v$ of law $\mu$. Eligible real $q$ obey $w(q)\in u+hI$. When $q_*=(1-e^{-u})^{-1}$ lies in $[2P,T/2]$, the eligible interval lies in $[P,T]$, all its numbers are $q_*(1+o(1))$, and its length is $(1+o(1))h|I|q_*(q_*-1)$. These estimates are uniform since $hS=o(1)$. The strict inequality $2-1/\alpha>17/30$ permits the short-interval prime number theorem throughout this range. Thus the weighted prime kernel is $(1+o(1))h|I|k(u)$, where $k(u)=q_*/\log q_*$ decreases in $u$ for large $q_*$. On the remaining edges, $q_*\asymp Q$ for $Q=P$ or $T$, and Brun–Titchmarsh bounds the kernel by $O_I(hQ/\log Q)$. Indeed the unclipped interval fits into one of length $O_I(hQ^2)$, a fixed positive power of $Q$ or greater. Integrating over $|v-y|\ll_{C,I}1/Q$ costs $O_{C,I}(hD_*/\log P)$. When $T<4P$ everything is an edge. The same bounds hold with a strict upper cutoff prime, since excluding it affects only an edge.

The middle interval has endpoints $a=w(T/2)$ and $c=w(2P)$ when nonempty. Change variables to obtain
\[
 \int_a^c k(u)\,du=\int_{2P}^{T/2}\frac{dq}{(q-1)\log q}=m_{P,T}+o(1)
\]
uniformly, by Mertens and the negligible edge mass. The endpoint quantities $ak(a),ck(c),bk(a)$ are $O_C(1/\log P)$. Integrate $k(u)$ against the measure with cumulative function $J(u)=\mu([y-(u+b),y])$. It satisfies $0\le J(u)\le2(u+b)D_*$, since $u\ge a\gg1/T\gg h$. Integration by parts using $-k'\ge0$ bounds the result by $2D_*[\int_a^c k+O_C(1/\log P)]$, with endpoints included. With bounded $D$, instead subtract $L(u+b)$ from $J(u)$. The absolute residual is at most $(H_-+o(1))(u+b)$ uniformly. Integration by parts gives (3), since $\int_a^c u(-k'(u))\,du=\int_a^c k+ak(a)-ck(c)$ and $b\int_a^c(-k')\le bk(a)$. The same upper estimate controls the relative PNT error. For fixed $j\ge1$, replacing $w(p)$ by $jw(p)$ gives the same integrated $O_{C,I,j}(h)$ bound when $D$ is bounded, replacing $k(u)$ by $k(u/j)/j$ and multiplying the endpoint coordinates by $j$.

## Finite upper density

For this step it suffices that $\Pr(|Y_P-y|\le2h)=O(h)$ at all small $h$. On $E=\{|Y-y|\le h\}$ separate the alternatives of a mark in $(P,Z]$, tail $W_Z=Y-Y_Z>h$, and neither. The third implies $|Y_P-y|\le2h$. For the other alternatives use
\[
 \mathbb E[B_p\mathbf1_{\{Y\in J\}}]
 =\frac1{p-1}\mathbb E[(1-B_p)\mathbf1_{\{Y+w(p)\in J\}}]. \tag{4}
\]
For $(P,S]$, (2) with $b=0,\ I=[-1,1]$ bounds the summed marked probability by $2h(2\lambda+o(1))D_*$.

For $S<p\le Z$ take dyadic ranges $Q<p\le2Q$, clipped at the endpoints. At each $v$, eligible primes fit in an interval of length $O(hQ^2)$, and $|v-y|\ll1/Q$, since $Q\le Z$. This remains true for $Q$ near $Z$ by applying the inverse derivative bound on the clipped range $[Q,2Q]$. Equation (4) and Brun–Titchmarsh bound each range's integrated mass by $O(hD_*/\log Z)$. Enlarge the radius to $\max(2h,C/Q)=O(1/Q)$ before applying $D_*$. There are $O(\log\log Z)$ ranges. For the post-$Z$ tail use (4), Markov and the prime-counting upper bound:
\[
 \Pr(E,W_Z>h)\le h^{-1}\sum_{p>Z}\frac{w(p)}{p-1}\mu([y-3h,y+3h])\ll hD_*/\log Z.
\]
Consequently $D(h)\le C_0+(2\lambda+o(1))\sup_{t\ge2h}D(t)$. Since $2\log(43/30)<1$, dyadic induction descending from a fixed scale gives $\sup_{t>0} D(t)<\infty$. Here $D(t)\le1/(2t)$ away from zero.

## Factorial moments relative to the lower derivative

Assume bounded $D$, let $E_I=\{Y\in y+hI\}$, and take $N=\sum_{P<p\le S}B_p$. For each fixed $k\ge1$,
\[
 \limsup_{h\downarrow0}\left|\frac{\mathbb E[\binom Nk\mathbf1_{E_I}]}{h|I|}
       -L\frac{\lambda^k}{k!}\right|\le H_-\frac{\lambda^k}{k!}. \tag{5}
\]
Expand over $p_1<\cdots<p_k$ in $A$ and delete all indicated marks. The weights become $\prod(p_i-1)^{-1}$, the interval moves by $-\sum w(p_i)$, and the integral includes $\prod(1-B_{p_i})$. Removing this last factor costs $O_k(h/P)$. Indeed bound its complement by $\sum_i B_{p_i}$, apply (4) once more to that coordinate and bound the extra odds by $1/(P-1)$. The remaining unrestricted shifted sum is $O_k(h)$ even with one coordinate doubled. To see this, fix $p_2,\ldots,p_k$, and sum the smallest $p_1<T=p_2$ using $b=\sum_{i\ge2}j_iw(p_i)=O_k(1/T)$, where $j_i\in\{1,2\}$. For $k=1$ take $T=S,b=0$. Use the integrated kernel upper bound for the inner sum. The total weight of the other ordered entries is bounded at fixed $k$.

With all coefficients now one, apply (3) to that same inner sum. The uniform additive error stays $o(1)$ on summing the remaining odds since $m_{P,S}\to\lambda$. The total weight of increasing $k$-tuples tends to $\lambda^k/k!$, since repeated entries in the unrestricted product have weight $o(1)$. This proves (5).

## Avoidance and both derivatives

Put $G=\{B_p=0\text{ for }P<p\le Z\}$, so $\Pr(G)\to\alpha=e^{-\lambda}$. With bounded $D$, the terminal dyadic estimate and post-$Z$ argument above apply to any fixed $I$ and yield
\[
 \Pr(E_I,\{N=0\}\mathbin{\triangle}G)=o(h),\qquad
 \Pr(E_I,W_Z>\epsilon h)=O_{I,\epsilon}(h/\log Z). \tag{6}
\]
On $G$, $Y=Y_P+W_Z$. The event $G$ and the two variables $Y_P,W_Z$ are mutually independent before imposing $E_I$. Also $\Pr(W_Z>\epsilon h)=O_\epsilon(1/\log Z)$ unconditionally. The prefix probability of any fixed window is $O_I(h)$: on $G$ and $W_Z\le h$ it gives a full hit in a slightly larger window, with independent probability bounded below. For fixed $\epsilon>0$ compare the positions of $Y$ and $Y_P$ on $G$ across $\epsilon$-enlargements and contractions of $I$. The exceptional full-hit event costs $o(h)$ by (6). The exceptional prefix-hit event costs $o(h)$ by independence and the prefix upper bound. Letting $\epsilon\downarrow0$ therefore shows that prefix flatness (1) is equivalent, under bounded $D$, to $\Pr(E_I,G)/h\to\alpha L|I|$ for every $I$.

Under (1) it follows that $\Pr(E_I,N=0)/(h|I|)\to\alpha L$. Bonferroni's inequalities express this avoidance probability between the odd and even alternating partial sums of the localized factorial moments. At any finite truncation the error is at most the first omitted moment. Apply (5) and let the truncation increase to obtain
\[
 \limsup_{h\downarrow0}\left|\frac{\mu(y+hI)}{h|I|}-L\right|
 \le H_-\sum_{k\ge1}\frac{\lambda^k}{k!}
 =(\alpha^{-1}-1)H_- . \tag{7}
\]
The centering uses $\sum_{k\ge0}(-1)^k\lambda^k/k!=\alpha$. For truncation at $k$, the first omitted term divided by $h|I|$ has limsup at most $(|L|+H_-)\lambda^{k+1}/(k+1)!$. Take $I=[-1,0]$ to obtain $H_-=0$ since $\alpha>1/2$. Taking $I=[0,1]$ gives the right derivative.

Conversely, an ordinary derivative $L$ gives bounded $D$ and $H_-=0$, and $\Pr(E_I)/(h|I|)\to L$ for every $I$. Equation (5) and the same Bonferroni bounds imply $\Pr(E_I,N=0)/(h|I|)\to\alpha L$. Equation (6) transfers this to the prefix. This includes $L=0$.

## Scope

The criterion applies at irrational as well as rational centres. It requires flat finite-prefix mass in every fixed translated window of width $P^{-1/\alpha}$ around the centre. Establishing those asymptotics for one centre and $L>0$ would disprove the conjecture, while disproving them at every point and for every $L>0$ would prove it. The argument determines neither such conclusion.

Guth and Maynard, *New large value estimates for Dirichlet polynomials*, Corollary 1.3, https://annals.math.princeton.edu/2026/203-2/p06 . Montgomery and Vaughan, *The large sieve*, https://doi.org/10.1112/S0025579300004708 .
