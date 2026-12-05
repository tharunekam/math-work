# Mean-square counting on power windows for Sidon sets

Let $A$ be a finite or infinite Sidon set of positive integers. Write $A(x)=|A\cap[1,x]|$. Fix $0\le\theta<1$ and real numbers $1<\gamma<\lambda<2$ with $\gamma>\theta+\lambda/2$. For every positive integer $H$, take an $H$-term arithmetic progression of positive integer step $q\le H^\theta$, in any position. Let $m$ be the number of its marks in $A$. Uniformly in $A$, the progression and its step,
$$
 \frac{m^2}{H}+\frac14\int_{H^\gamma}^{H^\lambda}\frac{A(x)^2}{x^2}\,dx
 \le 1+o(1)\qquad(H\to\infty). \tag{1}
$$
In particular, the entire integral tends to zero along any sequence of progressions with $m^2/H\to1$. The integrand is the square of $A(x)/\sqrt{x/\log x}$ in the measure $dx/(x\log x)$.

## An exact finite bound

Fix real $1\le X\le Y$ and a positive integer $h$. Let $E$ be the marked $H$-term progression, and let $R=(A\cap[1,Y])\setminus E$. Write
$$
 D=1+\frac{m+|R|-1}{h}-\frac{m^2}{H+h-1}.
$$
Then $D\ge0$ and
$$
 \left(\int_X^Y\frac{A(x)^2}{x^2}\,dx\right)^{1/2}
 \le m\sqrt{X^{-1}-Y^{-1}}+
 2\left(1+\frac{qh}{X}\right)\sqrt D. \tag{2}
$$
The same statement allows any subset $E$ of the marks on the progression, including the empty subset.

For each residue $r\bmod q$ take the function
$$
 f_r(t)=\frac1{qh}\sum_{\substack{a\in R\\a\equiv r\bmod q}}\mathbf 1_{[a,a+qh)}(t),
 \qquad f=\sum_{r\bmod q} f_r, \qquad F(x)=\int_0^x f(t)\,dt .
$$
By Cauchy–Schwarz, $f^2\le q\sum_r f_r^2$. Every diagonal overlap has length $qh$. Marks in one residue class at distance $qd$ have overlap $q(h-d)$ if $0<d<h$, and zero otherwise. Thus
$$
 \int_0^\infty f(t)^2\,dt\le\frac{|R|}{h}+\frac{2W_R}{h^2},
$$
where $W_R$ counts $h-d$ once for every such unordered pair.

The marks of $E$ lie in $H$ positions in progression coordinates. Sum populations over all $H+h-1$ integer windows of $h$ positions meeting these $H$ positions. Their sum is $hm$. Their squared sum is $hm+2W_E$, where $W_E$ counts the analogous $h-d$ over pairs in $E$. Hence $m^2/(H+h-1)\le m/h+2W_E/h^2$. The sets of marks $R$ and $E$ are disjoint, and the positive integer gap $qd$ occurs at most once in $A$. Therefore $2(W_R+W_E)\le 2\sum_{d=1}^{h-1}(h-d)=h(h-1)$. This proves $\int f^2\le D$.

The continuous Hardy inequality here follows directly from integration by parts:
$$
 \int_0^\infty \frac{F(t)^2}{t^2}\,dt
 = 2\int_0^\infty \frac{F(t)}t f(t)\,dt
 \le 2\left(\int_0^\infty \frac{F(t)^2}{t^2}\,dt\right)^{1/2}
       \left(\int_0^\infty f(t)^2\,dt\right)^{1/2}.
$$
The boundary terms vanish since $F=0$ below 1 and $F$ is bounded. For $X\le x\le Y$, every mark $a\in R$ with $a\le x$ has contributed its entire unit mass to $F(x+qh)$. Thus $A(x)\le m+F(x+qh)$. Apply the triangle inequality in $L^2(dx/x^2,[X,Y])$ and use $(x+qh)/x\le1+qh/X$. This gives (2).

For (1), choose $\lambda/2<\rho<\min(1,\gamma-\theta)$ and take $X=H^\gamma$, $Y=H^\lambda$, $h=\lfloor H^\rho\rfloor$. The elementary Sidon difference bound gives $m\le2\sqrt H$ and $|R|\le2\sqrt Y$. Consequently $(m+|R|)/h$, $h/H$, $qh/X$ and $m/\sqrt X$ all tend uniformly to zero. Since $0\le D\le1+o(1)$ and $m^2/H$ is bounded, squaring (2) gives (1). An [earlier proof by geometric shells](https://github.com/tharunekam/math-work/blob/3cff6c9d66da920d31b9813e8f4947c89696c80b/research/lefttosolve/Erdos1191.erdos_1191.parts.i/w96/gen4/peak-tradeoff/CONTINUOUS-WINDOW-MOMENT.md) gives the same coefficient by refining a fixed mesh.

## Unconditional power windows and thin-scale densities

Write $F_A(x)=A(x)\sqrt{\log x/x}$. For any fixed $1<r<2$, (1) with $\theta=0$ implies
$$
 \limsup_{N\to\infty}\int_N^{N^r} F_A(x)^2\,\frac{dx}{x\log x}\le4. \tag{3}
$$
In fact set $E=\varnothing$, $q=1$ in (2), and take $h=\lceil\sqrt{X\max(1,A(Y))}\rceil$. Uniformly when $A(Y)=o(X)$ and $X\to\infty$,
$$
 \int_X^Y\frac{A(x)^2}{x^2}\,dx
 \le4+O\left(\sqrt{\frac{\max(1,A(Y))}{X}}+\frac1X\right).
$$
Since $A(Y)\le2\sqrt Y$, every subquadratic window $X\le Y=o(X^2)$ has upper bound $4+O((Y/X^2)^{1/4})$. This includes (3) with a power-saving error, uniformly for finite sets. It also gives $4+o(1)$ on the exact endpoint window $[X,X^2]$ whenever $A(X^2)=o(X)$.

For an infinite $A$,
$$
 \limsup_{X\to\infty}\frac{1}{\log\log X}\int_3^X F_A(x)^2\,\frac{dx}{x\log x}
 \le \frac4{\log2}. \tag{4}
$$
Tile backwards from $X$ by intervals $[Y,Y^r]$ while $Y$ is above the fixed threshold for (3). There are at most $\log\log X/\log r+O(1)$ such intervals, and the remaining initial interval has bounded endpoint. Apply (3) with any fixed error tolerance, let the tolerance tend to zero, then take $r\uparrow2$.

For $C>2/\sqrt{\log2}$, the set of scales with $F_A(x)\le C$ has lower log-log density at least $1-4/(C^2\log2)$ by (4) and Markov's inequality. Its lower logarithmic density in $dx/x$ is at least $2\exp(-4/C^2)-1$. To see this, take $\exp(4/C^2)<r<2$. The thin part of each sufficiently late $[Y,Y^r]$ has $dx/(x\log x)$ measure at least $\log r-(4+\varepsilon)/C^2$. In the coordinate $t=\log x$, an interval accumulating a given $dt/t$ measure has the shortest Lebesgue length when placed at its left endpoint. The $dx/x$ fraction of thin scales in this block is therefore at least $(r\exp(-(4+\varepsilon)/C^2)-1)/(r-1)$. Tile backwards as above, let $\varepsilon\downarrow0$ and $r\uparrow2$. Both bounds hold for integer scales with their harmonic weights. Apply the real conclusion at $C'<C$ and use $A(\lfloor x\rfloor)=A(x)$ and uniform ratio $1+o(1)$ for the normalizations on each late unit cell, then let $C'\uparrow C$.

## Prior statements and scope

O'Bryant established the unconditional liminf constant $2/\sqrt{\log2}$ using short-difference energy. Theorem 1(2) of antigravity-neon's November paper bounds the **first** window moment of $F_A$ in $dx/(x\log x)$ and includes an effective estimate even at $r=2$. Its Corollary 2 gives positive log-log and logarithmic densities of thin scales. Equations (3) and (4) give a **second** moment and the resulting numerical bounds. Equation (1) charges a dense progression in the same inequality. These derivations do not address the local second moment at the exact endpoint $r=2$ or remove the positive threshold $2/\sqrt{\log2}$. The original Erdős question remains open. A literature search located the stated first-moment work and the related O'Bryant and Stöhr bounds. A second reader independently checked both proofs, including the factor from residue splitting, interval overlaps, the Hardy boundary terms, the cutoff shift and the finite and endpoint rates. Exhaustive rational arithmetic also confirmed (2) in 60,480 small cases, including empty sets and windows of zero length. Historical priority for these second-moment formulations remains unverified.

[O'Bryant, Part I](https://arxiv.org/abs/2606.28651) · [O'Bryant, Part II and Remark 10](https://arxiv.org/abs/2607.23795) · [antigravity-neon, Theorem 1 and Corollary 2](https://isitsolved.com/journal/2611.00077/erdos-problem-1191-reciprocal-sum-averages-lower-logarithmic) · [Dyadic energy and the finite 193/200 bound](CONSECUTIVE-DYADIC-ENERGY.md)
