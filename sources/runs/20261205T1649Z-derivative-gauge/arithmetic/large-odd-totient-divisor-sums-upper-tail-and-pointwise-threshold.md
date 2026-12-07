# Upper-tail totient divisor sums in the full terminal measure

Put $d(m)=\operatorname{odd}(\phi(m))$, $c_o=e^\gamma/2$, $R_m=\phi(m)/m$, $T=1/(R_m-x)$ for $R_m>x$, and write $\log_k$ for iterated natural logarithms. All labels are squarefree and satisfy the genuine condition $P^+(m)\le T$. Use the original weights $V_j(m)=T(\log m/\log T)^j/[m(\log T)^2]$, $j=0,1,\dots$. The following two scales have different meanings.

1. For $\lambda>1$, each interval $J$ compactly contained in $(0,1)$ of positive length, and fixed $j$,
$$
 \int_J\sum_{\substack{e^L<T\le e^{2L}\\
       \sigma_{-1}(d(m))\ge\lambda c_o\log_3T}}V_j(m)\,dx
   =\exp\{-(\log L)^{\lambda+o(1)}\}.
 \tag{1}
$$
2. For some absolute constant $C_0$, at **every** $0<x<1$ and every fixed $j$,
$$
 \sum_{\substack{T\ {\rm sufficiently\ large}\\
       \sigma_{-1}(d(m))\ge c_o(\log_2T+\log_3T+C_0)}}
        V_j(m)<\infty .
 \tag{2}
$$
In particular any coefficient strictly above $c_o$ suffices in front of $\log_2T$. Every smaller leading coefficient fails on a dense continuum of irrational centres, on genuine arbitrarily deep one-prime alignments. The additive term in (2) is an upper bound; only the leading coefficient is asserted sharp.

The analytic inputs are the classical Mertens product estimate with the prime number theorem remainder, Brun–Titchmarsh (H. L. Montgomery and R. C. Vaughan, *The large sieve*, Mathematika **20** (1973), 119–134), and Linnik's absolute-exponent least-prime theorem (e.g. T. Xylouris, *On the least prime in an arithmetic progression and estimates for the zeros of Dirichlet L-functions*, Acta Arith. **150** (2011), 65–91). No numerical value of Linnik's exponent is needed.

## An exponential tilt for all the shifted prime factors

Let $Y\to\infty$, $H=\log_2Y$, $h\ge H$, and $g_h(p)=\sum_{\ell\mid p-1,\ \ell>h}1/\ell$ over primes. Under reciprocal weights $1/\phi(m)$ on all squarefree labels with primes up to $Y$, normalized to total mass one, primes are chosen independently with probabilities $1/p$. The same holds with probabilities at most $O_b(1/p)$ after tilting by $\exp(b\log m/\log Y)$, $b\ge0$ fixed, and the total unnormalized tilted mass is $O_b(\log Y)$. Indeed the Euler factors are $1+p^{b/\log Y}/(p-1)$ and their product differs by a bounded factor from the case $b=0$ since $\sum_{p\le Y}\log p/p=O(\log Y)$. We claim, uniformly in $h\ge H$,
$$
 \log\mathbb E_b\exp\left(h\sum_{p\mid m}g_h(p)\right)
   \ll_b 1+H/\log h .
 \tag{3}
$$
Expand $e^{h g_h(p)}=\prod_{\ell\mid p-1,\ \ell>h}(1+a_\ell)$ with $a_\ell=e^{h/\ell}-1\ll h/\ell$. For $a(d)=\prod_{\ell\mid d}a_\ell$ on squarefree $d$ with primes above $h$, taking the outer logarithm gives the upper bound
$$
 C_b\sum_{d>1}a(d)\sum_{\substack{p\le Y\\p=1\bmod d}}1/p .
$$
The inner sum is $O(\log(2d)/d+H/\phi(d))$ for $2\le d\le Y$. Bound the sum up to $d^2$ trivially by the reciprocal sum for $1+kd$ with $k\ge1$. For the rest use Brun–Titchmarsh $\pi(z;d,1)\ll z/(\phi(d)\log z)$ for $z\ge d^2$ and partial summation. Extend the resulting nonnegative divisor sums to infinity. Since
$$
 \sum_{\ell>h}{a_\ell\over\ell-1}\ll1/\log h,\qquad
 \sum_{\ell>h}{a_\ell\log\ell\over\ell}\ll1,
$$
the Euler sum of $a(d)/\phi(d)$ over $d>1$ is $O(1/\log h)$. Logarithmically differentiating the finite Euler product for $\sum a(d)/d$, or expanding $\log d=\sum_{\ell\mid d}\log\ell$ before summing, bounds its log-weighted sum by $O(1)$. Both displayed prime estimates follow from partial summation and Chebyshev's bound. This proves (3).

Write $D_h=\prod_{3\le\ell\le h}(1-1/\ell)^{-1}$. For every $m$,
$$
 \sigma_{-1}(d(m))\le D_h
   \exp\left((1+O(1/h))\sum_{p\mid m}g_h(p)\right).
 \tag{4}
$$
This follows by saturating the odd primes up to $h$, then using $-\log(1-1/\ell)\le(1+O(1/h))/\ell$ on the remaining primes dividing the exact totient.

## Supercritical integrated shelf

The unrestricted tilted reciprocal mass on $\sigma_{-1}(d(m))\ge \lambda c_o\log H$ is at most $\exp(-H^{\lambda-o(1)})$. Indeed, given any small $\eta>0$ with $\lambda-\eta>1$, choose $h=H^{\lambda-\eta}$. Mertens gives $D_h=(1+o(1))c_o(\lambda-\eta)\log H$. The condition on $\sigma_{-1}$ forces the sum in (4) to exceed a positive constant depending only on $\lambda,\eta$. Markov and (3) bound its normalized probability by $\exp(-c_{\lambda,\eta}H^{\lambda-\eta})$. The total Euler factor $O_b(e^H)$ is absorbed. Fixed polynomial height weights are absorbed by the tilt. This remains true with $(\lambda+o(1))c_o\log H$ as threshold.

For the genuine upper integrate on $x\in J$, $e^L<T\le e^{2L}$, as in the lower-tail companion. For each $m$, $dx=dt/t^2$ under $x=R_m-1/t$, and $V_j(m)\ll_J t(1+\log m/L)^j/(\phi(m)L^2)$. This costs $O_J((1+\log m/L)^j/(\phi(m)L))$ for each term of the relaxed pool $P^+(m)\le Y=e^{2L}$. Here $H=\log(2L)$. This yields the upper in (1).

For the lower choose a fixed seed $B$ with $R_B$ inside $J$. Such a seed exists by density of finite Euler products. Put $Y=e^L$, $H=\log_2Y$, and fix $\eta>0$. Set $u=H^{\lambda+\eta}$, $Q=\prod_{3\le\ell\le u}\ell^A$ with integer $A$ fixed sufficiently large depending on $\lambda,\eta$. Then
$$
 \sigma_{-1}(Q)=D_u\prod_{3\le\ell\le u}(1-\ell^{-A-1})
    >(\lambda+\eta/2)c_o\log H
$$
eventually. Linnik's theorem on the least prime in a reduced progression supplies $Q<p\ll Q^{C}$ with $p=1\bmod Q$, with absolute constants. The lower bound $p>Q$ uses that $1$ is not prime. We have $\log p\ll_A u=o(\log Y)$. For every prime $r\in(\sqrt Y,Y]$ form $m=Bpr$. These are distinct squarefree labels for large $Y$ with $Q\mid\phi(m)$, $\log m\ge L/2$ and $R_m$ uniformly interior to $J$. Therefore $x=R_m-1/t$ belongs to $J$ throughout the true time shelf $Y<t\le Y^2$, and $P^+(m)\le Y$. Integrating the genuine weight gives $\gg_{B,j}1/(\phi(m)L)$ per label. The sum over $r$ is $\gg_B1/(pL)$ by Mertens. This yields $\exp(-O_{\lambda,\eta}(H^{\lambda+\eta}))$. Let $\eta$ decrease to finish (1).

For any fixed $D>0$ and $\eta>0$, (1) also holds with the additional genuine requirements $0<r-Q_{m/r}\le r^{-D}$ and $P^+(m/r)<r^\eta$, where $r=P^+(m)$. Indeed in the lower proof replace $(\sqrt Y,Y]$ by $(Y^b,Y^c]$ with $0<b<c<1/(D+2)$. Mertens still gives positive harmonic mass, and $\log m\ge bL$ suffices for each fixed moment. The forced prime $p$ has $\log p=o(L)$; hence the seed and $p$ lie below $r^\eta$. The exact offset is $r/(1+R_m t/(r-1))\ll r^2/t$ on the full time shelf, and $t\le r^{2/b}$. The same upper applies.

## Pointwise summability

On each ordinary dyadic time block $U<T\le2U$ set $Y=2U$, $H=\log_2Y$ and $h=(\log Y)H$. The classical prime number theorem with its usual quantitative error in Mertens' product gives $D_h=c_o\log h+o(1)=c_o(H+\log H)+o(1)$. In fact $D_h=e^\gamma\log(h)/2+O_N((\log h)^{-N})$ for each fixed $N$. Uniformly on this block $\log_2T+\log_3T=H+\log H+o(1)$. For any fixed sufficiently large absolute $C_0$, (4) shows that the event in (2) forces $\sum_{p\mid m}g_h(p)\ge C_0/(2H)$ for large $U$. Markov and (3) bound the full tilted reciprocal pool there by
$$
 O_b(\log Y)\exp\{O_b(1+H/\log h)-C_0(\log Y)/2\}.
$$
For example taking $C_0=16$ eventually works for every fixed $b$; the lower-order term is bounded as $U\to\infty$. The true $V_j$ cost at a single centre is bounded by $O_{x,j}(U)$ times this unrestricted pool with a fixed tilt absorbing its polynomial height. The resulting negative power of $U$ is summable over dyads. This proves (2) with unrestricted sizes and ranks.

## The leading constant for all-centre absolute finiteness

Fix any seed $B$ with $R_B$ interior to a prescribed interval. Take $u_i\to\infty$ and $Q_i=\operatorname{odd}(\operatorname{lcm}(1,\dots,\lfloor u_i\rfloor))$. Then $\log Q_i\asymp u_i$ by Chebyshev and
$$
 \sigma_{-1}(Q_i)=c_o\log u_i+o(1).
$$
Indeed, in its product relative to $D_{u_i}$ the missing factors are $1-\ell^{-\lfloor\log u_i/\log\ell\rfloor-1}$. For $\ell\le\sqrt{u_i}$ their losses total $O(1/\sqrt{u_i})$, since each is at most $1/u_i$. For $\ell>\sqrt{u_i}$ their total is bounded by $\sum_{n>\sqrt{u_i}}1/n^2=O(1/\sqrt{u_i})$. Apply the quantitative Mertens estimate above.

Choose a prime $p_i=1\bmod Q_i$ by Linnik. A second choice at the same level is obtained by requiring $1\bmod Q_i$ and $-1\bmod p_i$ by Linnik at the coprime combined modulus $p_iQ_i$. Both choices satisfy $c u_i\le\log p_i\le C u_i$ for fixed absolute $c,C>0$. Put $m_i=B\prod_{k\le i}p_k$ and $x=\lim R_{m_i}$. Take $u_1$ large and $u_{i+1}/u_i\ge K$ for a fixed large absolute $K$. The primes increase, $\log m_i\ll u_i$, and the limit stays inside the prescribed interval. Different paths give different centres: at first divergence the two new ratios have a gap $\ge R_{m_{i-1}}/(p_i p'_i)$, larger than the subsequent reciprocal tails $O(\exp(-c u_{i+1}))$ by increasing $K$. Thus the examples give continuum many centres in every interval.

The true gaps satisfy $R_{m_i}-x\sim x/p_{i+1}$, giving $T_{m_i}\sim p_{i+1}/x$ and $\log_2T_{m_i}=\log u_{i+1}+O(1)$. By taking $K$ large one gets $T_{m_i}\ge m_i^2$, so $x$ is irrational by rational separation $R_{m_i}-a/b\ge1/(bm_i)$ whenever positive. Every $m_i$ is eligible and $V_j(m_i)\gg_x T_{m_i}/[m_i(\log T_{m_i})^{j+2}]\to\infty$ for each fixed $j$. The last offset is exactly $T_{m_{i-1}}p_i/T_{m_i}\ll_x p_i^2/p_{i+1}$.

For any prescribed fixed depth $A$, take $u_{i+1}=K u_i$ with $K$ large depending also on $A$. Then the last offset is $<p_i^{-A}$ and $\sigma_{-1}(d(m_i))\ge c_o(\log_2T_{m_i}-O_A(1))$. For depth beyond every fixed $A$ in one construction, take $u_i=e^{i^2}$ after a sufficiently large initial index. The same proof gives offsets $<p_i^{-A}$ eventually for each fixed $A$ and $\sigma_{-1}(d(m_i))\ge(c_o-o(1))\log_2T_{m_i}$. Conditioning the independent prime model to select precisely $m_i$ through $2T_{m_i}$ gives mass $\asymp1/(\phi(m_i)\log T_{m_i})$; the mean remaining Euler loss is $O(1/(T_{m_i}\log T_{m_i}))$. Hence the right upper density at $x$ is infinite. This proves the leading-constant sharpness and specifies the density regime of the examples.
