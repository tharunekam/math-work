# Necessary fluctuations in uniform logarithmic representation counts

For $A\subseteq\mathbb N_0$, write $r(n)$ for its ordered sum count. Let
\[
 k(n)=\lfloor\log_2(n+1)\rfloor,\qquad g(n)=2k(n),\qquad e(n)=r(n)-g(n).
\]

Suppose $|e(n)|\le(B+o(1))\sqrt{k(n)}$ on all sufficiently large rows. Then $B^2\ge 2+10^{-6}/\log17$. The first argument below gives the classical threshold $B\ge\sqrt2$, and the neighboring-radii argument supplies the stated strict improvement. For $0\le b<B$ with $b^2<2$, put
\[
 T_b=\{n: |e(n)|>b\sqrt{k(n)}\},\qquad \tau=\frac{2-b^2}{B^2-b^2}.
\]
The upper natural density of $T_b$ is at least $\tau$. For every $t>0$ with $e^{-t}<\tau$, its lower natural density is at least
\[
 -\frac1t\log(1+e^{-t}-\tau).
\]

For the worker's band $2\lceil\sqrt k\rceil$, the rows with $|e|>\sqrt k$ have upper density at least $1/3$ and lower density at least $\log(6/5)/\log 6$. The rows with any error have upper density at least $1/2$ and lower density at least $\log(4/3)/\log 4$. These bounds concern an infinite witness. Individual finite certificates can have different frequencies.

## Radial energy

Let $F(z)=\sum_{a\in A}z^a$, $G(z)=\sum_{n\ge0}g(n)z^n$ and $E=F^2-G$. The staircase target gives the exact identity
\[
 G(z)=\frac{2}{1-z}\sum_{j\ge1}z^{2^j-1}.
\]
Take $s\downarrow0$, $\rho=e^{-s/2}$ and $L=\log(1/s)$. All norms below use normalized Haar measure on $|z|=\rho$. Splitting at $2^j=1/s$ shows that $\sum_j\rho^{2^j-1}=O(1+L)$. The integral of $|1-\rho e^{i\theta}|^{-1}$ is also $O(1+L)$ by the identity for its squared denominator and $\sin(|\theta|/2)\ge|\theta|/\pi$ on $[-\pi,\pi]$. Hence $\|G\|_1=O((1+L)^2)$.

Set $M_s=F(e^{-s})$ and $c=2/\log 2$. Parseval and multiplication of absolutely convergent series give
\[
 \|F^2\|_1=M_s,\qquad M_s^2=\sum_n r(n)e^{-sn}\sim cL/s,
\]
\[
 \left(\sum_n e(n)^2e^{-sn}\right)^{1/2}=\|E\|_2
 \ \ge\ \|E\|_1\ \ge\ M_s-O((1+L)^2).
\]
For the middle equivalence, $r(n)=c\log(n+1)+O(\sqrt{\log(n+2)})$. Also
\[
 s\sum_n |\log(n+1)-L|e^{-sn}=O(1).
\]
When $s(n+1)\le1$, compare the decreasing function $-\log u$ with its integral on $(0,1]$. For the other terms use $\log u\le u$ and the geometric first-moment sum. Cauchy–Schwarz treats the square-root error. Thus
\[
 \liminf_{s\downarrow0}\frac{s}{L}\sum_n e(n)^2e^{-sn}\ge c. \tag{1}
\]
The classical square-root fluctuation mechanism and a weighted gap refinement appear in the companion note on repeated gaps. Equation (1) uses the dyadic search target directly. [Erdős and Sárközy, *Problems and results on additive properties of general sequences II*, p. 201](https://www.renyi.hu/~p_erdos/1986-12.pdf)

## Counting the rows that fluctuate

Outside $T_b$ the squared error is at most $b^2k(n)$. On $T_b$ it is at most $(B^2+o(1))k(n)$. Replacing $k(n)\log 2$ by $L$ in either normalized radial sum costs $o(1)$ by the log estimate. Comparing with (1) gives $B^2\ge2$ and
\[
 \liminf_{s\downarrow0}s\sum_{n\in T_b}e^{-sn}\ge\tau.
\]
Abel summation bounds this liminf by the upper natural density. In fact an eventual bound $\#(T_b\cap[0,N))\le(d+o(1))N$ gives upper radial density at most $d$.

For the lower natural density, take $N$ along a sequence on which $\#(T_b\cap[0,N))/N\to d$ and put $s=t/N$. Among subsets of $[0,N)$ of a given size the first consecutive integers maximize the exponential sum. The tail contributes at most $e^{-t}+o(1)$. This gives $\tau\le1-e^{-td}+e^{-t}$ and the claimed bound. Taking $t=\log(2/\tau)$ gives the two explicit lower densities.

## A strict improvement from holomorphicity at neighboring radii

There is a uniform numerical gap above the square-root threshold:
\[
 B^2\ \ge\ 2(1+\eta),\qquad \eta=\frac{10^{-6}}{2\log17}.
\]
The constant is explicit. The argument does not optimize it. The upper natural density bound above can also be increased to $[2(1+\eta)-b^2]/(B^2-b^2)$ when the numerator is positive. The simpler lower natural density bounds only use (1).

**Local discrepancy lemma.** Let $D=\{x+iy:1/8<x<17/8,\ |y|<1\}$ and $h(x+iy)=x^{-1/2}$. Every holomorphic $f$ on $D$ satisfies
\[
 J:=\int_D\big(|f(w)|-h(w)\big)^2\,dx\,dy\ \ge\ 10^{-6}. \tag{2}
\]

Assume $J<10^{-6}$. Whenever $|w-1|\le53/64$, the radius-$1/32$ disk about $w$ lies inside $D$. Applying the area submean inequality to $|f|^2$, and then the $L^2$ triangle inequality on that disk, gives $|f(w)|\le\sqrt8+32\sqrt J/\sqrt\pi<3$. Cauchy's estimate on circles of radius $1/16$ now gives $|f'|\le48$ on $|w-1|\le49/64$. On the same disk $|\nabla h|\le(64/15)^{3/2}/2<5$, so $|f|-h$ is $55$-Lipschitz. If its absolute value reached $2/5$ anywhere on $|w-1|\le3/4$, it would be at least $1/5$ on a disk of radius $1/275$ contained in $|w-1|\le49/64$. This would give $J\ge\pi/(25\cdot275^2)>10^{-6}$. Thus $|f|\ge 1/\sqrt{7/4}-2/5>1/3$ on the radius-$3/4$ disk.

On that disk $\log|f|$ is harmonic, while $\Delta\log h=1/(2x^2)\ge1/8$. Set $R=3/4$ and $\phi(w)=(R^2-|w-1|^2)^2$ on the disk. Both $\phi$ and its outward normal derivative vanish on the boundary. In polar coordinates,
\[
 \int\phi=\frac{\pi R^6}{3},\qquad
 \Delta\phi=16|w-1|^2-8R^2,\qquad
 \|\Delta\phi\|_2=8\sqrt{\pi/3}\,R^3.
\]
Green's identity and $|\log|f|-\log h|\le3\,||f|-h|$ give
\[
 \frac{\pi R^6}{24}
 \le\int\phi\,\Delta(\log h-\log|f|)
 =\int(\log h-\log|f|)\Delta\phi
 \le3\sqrt J\,8\sqrt{\pi/3}\,R^3.
\]
It follows that $\sqrt J\ge\sqrt{3\pi}\,R^3/576>10^{-3}$, a contradiction. This proves (2). The incompatibility between a prescribed nonharmonic log modulus and an analytic function also underlies geometric zero-packing discrepancy estimates. The elementary rectangle estimate above uses its own weight and constants. [Hedenmalm, *Bloch functions, asymptotic variance, and geometric zero packing*](https://people.kth.se/~haakanh/publications/hed-AJM2020.pdf)

**Application to the row generating function.** Write $V(s)=\sum_n e(n)^2e^{-sn}$ and $L_t=\log(1/t)$. For each $\theta$, apply (2) to the analytic function
\[
 f_{\theta,t}(w)=\frac{E(\exp(-tw+i\theta))}{\sqrt{cL_t/(2t)}} .
\]
On the vertical line $\Re w=x$ this uses radius $\rho=e^{-tx}$, hence $s=2tx$. By the radial $L^1$ estimate, uniformly over $x\in[1/8,17/8]$,
\[
 \mathbb E_\theta |f_{\theta,t}(x+iy)|\ \ge\ (1-o(1))x^{-1/2}.
\]
Indeed $M_{2tx}^2\sim c\log(1/(2tx))/(2tx)$ and $\log(1/(2tx))/L_t\to1$ uniformly on this interval. The angular mean is independent of $y$. Its second moment is $2tV(2tx)/(cL_t)$. Integrating the identity for the squared discrepancy over $D$ therefore yields
\[
 10^{-6}\ \le\ \frac{2}{cL_t}\int_{t/4}^{17t/4}V(s)\,ds-2\log17+o(1). \tag{3}
\]
In particular the limsup of $sV(s)/(c\log(1/s))$ is at least $1+\eta$. The global cap on $e(n)^2$ gives a limsup at most $B^2/2$. This proves the strict bound on $B$.

For the strengthened upper density, put $d=\overline{\mathrm{dens}}(T_b)$. The count estimate and Abel summation from the preceding section give
\[
 \limsup_{s\downarrow0}\frac{sV(s)}{c\log(1/s)}
 \le \frac{b^2+(B^2-b^2)d}{2}.
\]
Combining with (3) gives the stated improvement. In particular a prescribed all-horizon envelope with leading constant $B<\sqrt{2(1+\eta)}$ fails for some finite horizon, by finite-prefix compactness when its row bounds are fixed in advance. The worker's leading constant is $B=2$ and lies above this obstruction.

## Every logarithmic slope and every set

For every $A\subseteq\mathbb N_0$ and every $a>0$, with no a priori envelope or limit hypothesis, one has
\[
 \limsup_{N\to\infty}\frac{1}{aN\log N}
       \sum_{0\le n<N}\big(r_A(n)-a\log(n+1)\big)^2
 \ \ge\ 1+\eta,\qquad \eta=\frac{10^{-6}}{2\log17}.          \tag{4}
\]
In particular
\[
 \limsup_{n\to\infty}
 \frac{|r_A(n)-a\log(n+1)|}{\sqrt{a\log(n+1)}}
 \ \ge\ \sqrt{1+\eta}.                                       \tag{5}
\]
Theorems of Horváth and of Chen and Tang give the unit lower bound for more general increasing targets. The explicit neighboring-radii argument above concerns logarithmic targets. [Horváth, *An improvement of a theorem of Erdős and Sárközy*](https://doi.org/10.1556/Pollack.2.2007.S.14) · [Chen and Tang, *On a theorem of Erdős and Sárközy*, Theorem 1](https://publi.math.unideb.hu/paper/1823)

To prove (4), take the staircase $g_a(n)=a(\log2)k(n)$. It differs from $a\log(n+1)$ by at most $a\log 2$. Its generating function is a constant multiple of $G$ and retains the $O_a((1+L)^2)$ circle $L^1$ bound. Let $e_a(n)=r_A(n)-g_a(n)$ and $V_a(s)=\sum_n e_a(n)^2 e^{-sn}$. If the limsup of $sV_a(s)/(aL)$ is infinite, the desired lower bound on radial energies already holds. Otherwise $V_a(s)=O_a(L/s)$ for all sufficiently small $s$, with the implicit constant also allowed to depend on $A$. Hence
\[
 \left|\sum_n e_a(n)e^{-sn}\right|
 \le V_a(s)^{1/2}\left(\sum_n e^{-sn}\right)^{1/2}
 = O_{A,a}(\sqrt L/s).
\]
Since $\sum_n g_a(n)e^{-sn}\sim aL/s$, it follows that $M_s^2\sim aL/s$. This is the only mass estimate required by the proof of (3). Applying that proof with $a$ in place of $c$ gives radial limsup at least $1+\eta$ in both cases.

Writing $P(N)=\sum_{n<N}e_a(n)^2$, Abel summation gives the exact identity
\[
 V_a(s)=(1-e^{-s})\sum_{N\ge1}P(N)e^{-s(N-1)}.
\]
A sharp-cutoff limsup of $P(N)/(aN\log N)$ below $1+\eta$ would give the same strict upper bound on the radial limsup, since $s^2\sum_{N\ge2}N\log N\, e^{-sN}\sim L$. This asymptotic follows from the geometric first-moment formula and the integrability of $u|\log u|e^{-u}$. Changing the target from $g_a(n)$ to $a\log(n+1)$ costs $O_a(\sqrt N)$ in prefix $L^2$ norm, which is $o(\sqrt{N\log N})$. This proves (4). A pointwise limsup strictly below the right side of (5) would contradict (4), since $\sum_{n<N}\log(n+1)\sim N\log N$.

## Exceptional-set repairs

The same energy inequality gives a bound without a uniform square-root band. Suppose $|r(n)-g(n)|=o(\sqrt{\log n})$ uniformly outside a set $T$ of natural density zero. Put $D_N=\max_{n<N}|r(n)-g(n)|$. Then
\[
 \limsup_{N\to\infty}\frac{\#(T\cap[0,N))\,D_N^2}{N\log N}\ \ge\ c(1+\eta). \tag{6}
\]

Apply (4) with $a=c=2/\log2$ and transfer to the staircase target by its bounded difference from $c\log(n+1)$. The nonexceptional contribution to the prefix sum is $o(N\log N)$. The remaining terms sum to at most $\#(T\cap[0,N))D_N^2$, proving (6).

In particular, if $\#(T\cap[0,N))\le N^{1/2+o(1)}$, then for every $\alpha<1/4$ there are arbitrarily large $n$ with $r(n)-g(n)\ge n^\alpha$. Negative deviations have magnitude $O(\log n)$. If $r(n)=O(\log n)$ everywhere in the tail, the exceptional count must reach order $N/\log N$ along a subsequence. If $r(n)/\log n\to2/\log 2$, the ratio of the exceptional count to $N/\log N$ is unbounded. These conclusions hold for arbitrary sets $A$ and require no complementary digit structure.
