# Counting before a dense terminal Sidon prefix

Let $S\subset[1,Y]$ be a finite Sidon set, $M=|S|$ and $S(x)=|S\cap[1,x]|$. Along any sequence with $Y\to\infty$ and $M/\sqrt Y\to1$,
$$
 \int_X^Z \frac{S(x)^2}{x^2}\,dx\longrightarrow0
 \qquad \left(\frac{\sqrt Y}{X}\to0,\quad X\le Z,\quad\frac ZY\to0\right). \tag{1}
$$
The convergence holds even for sets varying with $Y$, with no required rate for $M/\sqrt Y\to1$.

This determines a case of the finite question in §5 of Kevin O'Bryant’s *On the Thickness of Infinite Generalized Sidon Sets, I*. Take integers $Y=NM_0\to\infty$, $M_0\ge N^\beta$ for a fixed $\beta>0$, and $f(x)=\sqrt{x/\log x}$ for $x\ge2$. Then
$$
 \min_{1\le\ell\le M_0,\,\ell N\ge2}\frac{S(\ell N)}{f(\ell N)}\longrightarrow0
 \quad\text{if } |S|\sim\sqrt{NM_0}. \tag{2}
$$
For the half-open convention in O'Bryant’s paper, translate the set in $[0,Y)$ by one. This identifies its counts below integer checkpoints with the counts used here.

## Finite variance and Hardy's inequality

A more general bound permits simultaneous marks in an independently positioned arithmetic progression, including a progression outside $[1,Y]$. In a finite or infinite positive integer Sidon set $A$, let $E$ be any $m$ marks in an $H$-term arithmetic progression of step $q\ge1$. Put $R=(A\cap[1,Y])\setminus E$, $r=|R|$, choose an integer $h\ge1$, and write
$$
 w=qh,\quad T=Y+w,\quad z=r^2/T,\quad D=1+(m+r-1)/h-m^2/(H+h-1).
$$
Define $f(t)=w^{-1}\sum_{a\in R}\mathbf 1_{[a,a+w)}(t)$ and $F(t)=\int_0^t f(u)\,du$. The [finite shared difference estimate](CONTINUOUS-WINDOW-MOMENT.md) gives $\int_0^T f^2\le D$. It follows by summing window overlaps within each residue modulo $q$, and charging the positive gaps $qd$ of $E$ and $R$ to the same budget $\sum_{1\le d<h}(h-d)$. For $q=1$ and $E=\varnothing$ the corresponding integer sliding-window variance identity is Cilleruelo's Lemma 2.1. The inessential endpoint change here extends the smoothing to $[0,Y+h]$.

Since $F(T)=r$, Cauchy–Schwarz gives $0\le z\le D$. Put $c=r/T$. The centered function $g=(f-c)\mathbf1_{[0,T]}$ has integral zero and $\int g^2\le D-z$. Its primitive $G(t)$ equals $F(t)-ct$ on $[0,T]$ and vanishes for $t\ge T$. The continuous Hardy inequality gives $\int_0^T G(t)^2/t^2\,dt\le4(D-z)$. For completeness, integrate by parts to get $\int G^2/t^2=2\int (G/t)g$ and apply Cauchy–Schwarz. At zero $G(t)=-ct$ for $0\le t<1$, so the boundary term vanishes.

Every mark of $R$ at most $x$ has contributed its whole unit to $F(x+w)$. Hence $A(x)\le m+F(x+w)$. For $1\le X\le Z\le Y$, the triangle inequality and $(x+w)/x\le1+w/X$ give the finite bound
$$
 \left(\int_X^Z\frac{A(x)^2}{x^2}\,dx\right)^{1/2}
 \le \frac{m}{\sqrt X}+2(1+w/X)\sqrt{D-z}
          +\frac rT\left(\sqrt Z+\frac{w}{\sqrt X}\right). \tag{3}
$$
In particular, with $E=\varnothing$, $q=1$ and $\sqrt Y\ll h\ll X$ in the sense $\sqrt Y/h\to0$, $h/X\to0$, we have $D-z=1-M^2/Y+o(1)$. The final term in (3) tends to zero for $Z=o(Y)$ since $M\le2\sqrt Y$. This proves (1).

For integration through $Y$ there is a different sharp boundary term. If $I_F=\int_0^T F(t)^2/t^2\,dt$, integration by parts gives $I_F+z\le2\sqrt{DI_F}$. Thus $\sqrt{I_F}\le\sqrt D+\sqrt{D-z}$ and
$$
 \left(\int_X^Y\frac{A(x)^2}{x^2}\,dx\right)^{1/2}
 \le \frac m{\sqrt X}+(1+w/X)(\sqrt D+\sqrt{D-z}). \tag{4}
$$
For $E=\varnothing$, $M\sim\sqrt Y$ and $\sqrt Y=o(X)$, (4) gives a bound of $1+o(1)$ for the integral all the way through $Y$.

When $X=H^\gamma$, $Y=H^\lambda$, $q\le H^\theta$, $1<\gamma<\lambda<2$, $0\le\theta<1$ and $\gamma>\theta+\lambda/2$, choose $h=\lfloor H^\rho\rfloor$ with $\lambda/2<\rho<\min(1,\gamma-\theta)$. Then $D=1-m^2/H+o(1)$, $z=A(Y)^2/Y+o(1)$ and $m/\sqrt X+w/X=o(1)$ uniformly. For the second equality use $0\le A(Y)-r\le m\le2\sqrt H$ and $Y/H\to\infty$. Equation (3) now gives the joint bound
$$
 \frac{m^2}{H}+\frac{A(Y)^2}{Y}+\frac14\int_X^Z\frac{A(x)^2}{x^2}\,dx\le1+o(1)
 \qquad(X\le Z=o(Y)). \tag{5}
$$

## Grid minimum and its weighted mean

Write $\sigma=\liminf M^2/Y$. It lies in $[0,1]$ by the variance bound $z\le D$, using $E=\varnothing$, $\sqrt Y=o(h)$ and $h=o(Y)$. Choose fixed $\max(1/2,1/(1+\beta))<\gamma<\lambda<1$, $X=Y^\gamma$, $Z=Y^\lambda$. Equation (3) gives $\limsup\int_X^Z S(x)^2/x^2\,dx\le4(1-\sigma)$. The entire intermediate grid satisfies
$$
 \sum_{\ell:\;X\le\ell N<(\ell+1)N\le Z}
 \frac{(S(\ell N)/f(\ell N))^2}{(\ell+1)\log(\ell N)}
 \le \int_X^Z\frac{S(x)^2}{x^2}\,dx. \tag{6}
$$
Indeed the integral on one cell is at least $S(\ell N)^2/(N\ell(\ell+1))$ by monotonicity. Because $N\le Y^{1/(1+\beta)}=o(X)$, the weights in (6) sum to $\log(\lambda/\gamma)+o(1)$. This follows uniformly on every retained cell by comparison with $\int_{\ell N}^{(\ell+1)N} dx/(x\log x)$; the two incomplete boundary cells have vanishing measure. The minimum over all requested checkpoints is no larger than the minimum on these cells. Let $\lambda\uparrow1$ and $\gamma\downarrow\max(1/2,1/(1+\beta))$ to obtain
$$
 \limsup \min_{1\le\ell\le M_0,\,\ell N\ge2}\frac{S(\ell N)}{f(\ell N)}
 \le 2\sqrt{\frac{1-\sigma}{\log(\min(2,1+\beta))}}. \tag{7}
$$
The near-optimal case $\sigma=1$ proves (2) and makes the whole weighted sum in (6) tend to zero.

## Slowly growing and fixed grids

For $M_0\to\infty$ with $M_0=o(\log Y)$, **every extended value in $[0,\infty]$ occurs as the limit of the critical grid minimum**, under the same terminal condition $|S|\sim\sqrt Y$. The construction works for any choice of integers $M_0=M_0(p)\to\infty$, $M_0=o(\log p)$ along an unbounded sequence of primes $p$.

Take a primitive root $g\bmod p$. For $0\le i<p-1$ choose the least nonnegative CRT representative with residues $i\bmod (p-1)$ and $g^i\bmod p$. These $p-1$ representatives form Ruzsa's modular Sidon set. Equal sums modulo $p(p-1)$ determine both the sum and the product of the corresponding two nonzero labels in $\mathbb F_p$, hence their unordered pair. Translate the representatives by one to obtain a positive integer Sidon set $B\subset[1,p(p-1)]$. Put $N=\lceil p(p-1)/M_0\rceil$ and $Y=NM_0$. Then $|B|=\sqrt Y+O(1)$ and $\log Y\sim2\log p$.

Cilleruelo's Theorem 1.1 gives, uniformly over intervals $I\subset[1,Y]$,
$$
 |B\cap I|=|B|\,|I|/Y+O(Y^{3/8}).
$$
The error is $o(\sqrt Y/M_0)$. In particular every block $((\ell-1)N,\ell N]$ has $(1+o(1))\sqrt Y/M_0$ marks uniformly in $\ell$. Without deletion, the normalized count at checkpoint $\ell$ equals $(1+o(1))\sqrt{\ell\log(\ell N)/M_0}$, uniformly. The minimum is therefore asymptotic to $\sqrt{\log N/M_0}$ and diverges.

For prescribed $L\in[0,\infty)$ retain exactly $\lfloor L\sqrt{N/\log N}\rfloor$ of the marks in $[1,N]$ and all marks above $N$. The requested number is available because $\sqrt{N/\log N}=o(\sqrt Y/M_0)$. The deletion removes $O(\sqrt Y/M_0)=o(\sqrt Y)$ marks and preserves the Sidon property. The normalized first count tends to $L$. For every $2\le\ell\le M_0$ the untouched blocks alone give a lower bound
$$
 (1-o(1))\frac{\ell-1}{\sqrt\ell}\sqrt{\frac{\log N}{M_0}},
$$
which tends to infinity uniformly. This proves the classification.

When $M_0$ is a fixed positive integer, the classical Erdős–Freud fixed-proportion theorem implies $S(\ell N)\sim(\ell/M_0)\sqrt Y$ at each of the finitely many checkpoints of every asymptotically optimal family. Its minimum is then asymptotic to $\sqrt{\log N/M_0}$ and always tends to infinity. Thus the freedom to prescribe an arbitrary finite limit in the preceding construction uses the growth of $M_0$.

## The logarithmic grid and its terminal density deficit

Suppose $M_0/\log Y\to\kappa\in(0,\infty)$ and $|S|/\sqrt Y\to1$. Put $\delta=(1-|S|^2/Y)_+$ and write $G$ for the minimum in (2). Then
$$
 |G-\kappa^{-1/2}|\le\sqrt{\delta\log Y}+o(1).
 \tag{8}
$$
In particular, $\delta=o(1/\log Y)$ forces $G\to\kappa^{-1/2}$. Replacing the little-oh assumption by $\delta=O(1/\log Y)$ permits every limit $L\in[0,\kappa^{-1/2}]$.

For (8), use $E=\varnothing$, $q=1$, $h=\lfloor Y^{2/3}\rfloor$ and $c=|S|/(Y+h)$ in the finite variance bound above. Then $D-z\le\delta+O(Y^{-1/6})$. For every $N\le x\le Y$, the window primitive satisfies $F(x)\le S(x)\le F(x+h)$. Cauchy–Schwarz gives $|F(t)-ct|\le\sqrt{t(D-z)}$ for $0\le t\le Y+h$. Consequently
$$
 \left|\frac{S(x)}{\sqrt{x/\log x}}-c\sqrt{x\log x}\right|
 \le ch\sqrt{\frac{\log Y}{N}}
       +\sqrt{(1+h/N)(\delta+O(Y^{-1/6}))\log Y}
 \le\sqrt{\delta\log Y}+o(1).
$$
Here $N\sim Y/(\kappa\log Y)$, so both the first term and the error from $h/N$ vanish uniformly, even when $\delta\log Y$ grows. The minimum of the increasing comparison function on this grid is $c\sqrt{N\log N}\to\kappa^{-1/2}$. Cilleruelo's Theorem 1.1 also gives the stated little-oh rigidity directly, with an absolute constant in the discrepancy estimate. Equation (8) records the coefficient from the centered variance calculation.

To construct each claimed limit, take the preceding Ruzsa sets along primes, choosing $M_0\sim\kappa\log(p(p-1))$ before rounding $N$. Each complete block contains $(\kappa^{-1}+o(1))\sqrt Y/\log Y$ marks, uniformly by Cilleruelo's interval bound. For $L<\kappa^{-1/2}$ retain $\lfloor L\sqrt{N/\log N}\rfloor$ marks of the first block and leave all later blocks intact. For the upper endpoint keep the entire set. The first normalized count tends to $L$. For $\ell\ge2$ the untouched blocks and the retained marks give the lower bound
$$
 \frac{L-o(1)+(\ell-1)(\kappa^{-1/2}-o(1))}{\sqrt\ell},
$$
with both errors independent of $\ell$. For each $\epsilon>0$ both coefficients are at least $L-\epsilon$ eventually, so all these ratios are at least $(L-\epsilon)\sqrt\ell$ when $L>\epsilon$. At $L=0$ nonnegativity suffices. The number deleted, divided by $\sqrt Y/\log Y$, tends to $\kappa^{-1}-L/\sqrt\kappa$. Since the initial cardinality differs from $\sqrt Y$ by $O(1)$, the constructed sets satisfy
$$
 \delta\log Y\longrightarrow 2(\kappa^{-1}-L/\sqrt\kappa).
$$
This determines the order of deficit at which rigidity can fail. A classification of larger possible minima under this deficit bound is open here.

## More than logarithmically many checkpoints

Suppose $M_0/\log Y\to\infty$ and put $Q=\min(M_0,Y^{1/4})/\log Y$, so $Q\to\infty$. Every family of integer Sidon sets satisfies
$$
 G\le(2+o(1))\sqrt{\frac{\delta\log Y}{\log Q}}
       +o\!\left(\frac1{\sqrt{\log Q}}\right).
 \tag{9}
$$
In particular $G\to0$ whenever $\delta\log Y=o(\log Q)$. This includes every superlogarithmic grid at the deficit $\delta=O(1/\log Y)$ that permits a continuum of limits on a logarithmic grid.

For the proof take $X=\max(N,Y^{3/4})$, $Z=Y/(\log Y\log Q)$ and $h=\lfloor Y^{2/3}\rfloor$. Now $Z/X=Q/\log Q\to\infty$. In (3), $h/X\le Y^{-1/12}$, $D-z\le\delta+O(Y^{-1/6})$ and $|S|\le2\sqrt Y$. Multiplying the right side of (3) by $\sqrt{\log Y}$, the two mean terms are $O(1/\sqrt{\log Q})$ and $O(Y^{-5/24}\sqrt{\log Y})$. The error from $h/X$ is $o(1)$ since $0\le\delta\le1$. Thus
$$
  \sqrt{\log Y\int_X^Z S(x)^2\,dx/x^2}\le 2\sqrt{\delta\log Y}+o(1).
$$
Write $a=\lceil X/N\rceil$, $b=\lfloor Z/N\rfloor$ and $g_\ell=S(\ell N)/f(\ell N)$. The complete cells in (6) yield
$$
 \left(\sum_{a\le\ell<b}\frac{g_\ell^2}{\ell+1}\right)^{1/2}
 \le 2\sqrt{\delta\log Y}+o(1).
$$
Their harmonic weights sum to at least $\log((b+1)/(a+1))\ge\log(Z/X)-\log3$ because $X/N\ge1$. Since $\log(Z/X)=\log Q-\log\log Q$, this proves (9). If $\delta=O(1/\log Y)$, the harmonic weight of cells with $g_\ell\ge\epsilon$ stays bounded for every fixed $\epsilon>0$, while the total weight tends to infinity.

## Sharp cost of a small value on a sublogarithmic grid

Write $m=M_0$, $Y=mN$ and $g_\ell=S(\ell N)/\sqrt{\ell N/\log(\ell N)}$. Suppose $m\to\infty$, $m=o(\log Y)$. If the minimum $G$ stays bounded, then
$$
         \liminf m\delta\ge1. \tag{10}
$$
This constant is attained for every prescribed finite limit of $G$. On a logarithmic grid $m\sim\kappa\log Y$, a vanishing minimum requires $\liminf\delta\log Y\ge1/\kappa$, and this constant is attained as well.

A direct proof uses the classical Erdős–Turán finite Sidon bound $|B|\le\sqrt D+O(D^{1/4}+1)$ on an interval of $D$ integers. The marks strictly above $x=\ell N$ form a Sidon subset of an interval of length $Y-x$, so
$$
 M\le S(x)+\sqrt{Y-x}+O(Y^{1/4}+1).
$$
The same finite bound on $[1,Y]$ gives $M/\sqrt Y\le1+O(Y^{-1/4})$. Multiplying the bound on $M-\sqrt{Y-x}$ by $M+\sqrt{Y-x}$ gives $M^2-(Y-x)\le (S(x)+O(Y^{1/4}+1))(M+\sqrt{Y-x})$. For $m=O(\log Y)$ the logarithms of all checkpoints are uniformly asymptotic to $\log Y$. It follows that
$$
 m\delta\ge \ell-O\!\left(g_\ell\sqrt{m\ell/\log Y}+mY^{-1/4}\right). \tag{11}
$$
When $m=o(\log Y)$ and $g_\ell$ is bounded, the error is $o(\ell)$ uniformly because $\ell\ge1$. This proves (10). The same conclusion holds on $m\sim\kappa\log Y$ when $g_\ell\to0$. More generally, if $\limsup m\delta\le k$ for a fixed positive integer $k$, any indices with bounded values on a sublogarithmic grid, or vanishing values on a logarithmic one, eventually lie among the first $k$ checkpoints.

For the construction, take a prime $p$, set $V=p(p-1)$ and let $B\subset[1,V]$ be the ordinary $p-1$ mark CRT Sidon ruler. Fix $m=m(p)\to\infty$ with $m=O(\log V)$. Choose $0\le\alpha\le1$ and set
$$
 N=\lceil V/(m-\alpha)\rceil,\quad Y=mN,\quad t=Y-V,\quad S=t+B.
$$
Then $0\le t-\alpha N<m$, and $M=p-1$. Thus $m\delta=\alpha+o(1)$, since $V-(p-1)^2=p-1$. Cilleruelo's uniform interval discrepancy gives $B(v)=v/\sqrt V+O(V^{3/8})$ for $0\le v\le V$. Apply it at $(\ell N-t)_+$ to obtain, uniformly on the entire grid,
$$
 g_\ell=\frac{\ell-\alpha}{\sqrt\ell}\sqrt{\frac{\log V}{m-\alpha}}+o(1).
$$
The normalized discrepancy is $O(V^{-1/8}\sqrt{m\log V})$. Replacing the square root of $\log(\ell N)$ by that of $\log V$ costs $O(\log m/\sqrt{\log V})$ uniformly. Both errors vanish. The positive part covers $\alpha=1$, when $t\ge N$ and the first checkpoint is empty. The displayed main term increases with $\ell$, giving the minimum at the first checkpoint up to $o(1)$.

For $m=o(\log V)$ and finite $L\ge0$, choose $\alpha=1-L\sqrt{m/\log V}$ for all sufficiently large $p$. Then $G\to L$ and $m\delta\to1$. For $m\sim\kappa\log V$ and $0\le L\le1/\sqrt\kappa$, choose $\alpha=1-L\sqrt\kappa$. This gives
$$
 G\to L,\qquad \delta\log Y\to\kappa^{-1}-L/\sqrt\kappa. \tag{12}
$$
Consequently the exact constant in the logarithmic-grid necessary bound for $G\to0$ is attained. Formula (12) also improves the cost of first-block deletion for intermediate $L$. The optimal cost for those intermediate positive limits remains undetermined. For any fixed $k\ge1$, the separate choice $N=\lceil V/(m-k)\rceil$ and $t=mN-V$ leaves the first $k$ checkpoints empty with $m\delta\to k$. This attains the location bound in (11).

## Scope and precedents

O'Bryant asks for the possible values of the minimum for various functions and parameters. Formula (2) specifies the critical function, a polynomial lower bound on the number of checkpoints and asymptotically optimal terminal cardinality. Formula (7) bounds intermediate terminal densities. The fixed-grid and slowly growing grid classifications use classical finite distribution results and the CRT construction. Formulas (8) and (9) treat logarithmic and superlogarithmic growth with a quantified terminal deficit. Larger deficits on subpolynomial grids, the general question for arbitrary functions and checkpoint spacings, and the unrestricted infinite Erdős problem remain open here. Cilleruelo established the underlying centered short-window identity and interval discrepancy estimates. The argument applies Hardy's inequality to that variance, and (5) also charges a separate progression in the same gap budget. An independent reader checked the centered Hardy step, endpoint correction, passage to an intermediate grid point, the fixed and sublogarithmic grid cases, and the logarithmic-grid rigidity, thinning and translated-CRT arguments, including the positive-part correction at the first cutoff. Exact rational controls verified the centered variance and shifted-count bounds for 6,156 small inputs and the grid-cell inequality for 684 inputs. A separate replay of 1,692 translated finite rulers checked 11,844 positive-part and mark-count identities. Historical priority of the weighted grid corollaries remains unverified.

[O'Bryant, Part I, §5](https://arxiv.org/html/2606.28651v3#S5) · [Cilleruelo, Gaps in Dense Sidon Sets, Lemmas 2.1–2.2](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/gap.pdf) · [Ortega and Prendiville, §6 and Theorem 6.1](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.1239.pdf) · [Finite shared difference and Hardy estimates](CONTINUOUS-WINDOW-MOMENT.md)
