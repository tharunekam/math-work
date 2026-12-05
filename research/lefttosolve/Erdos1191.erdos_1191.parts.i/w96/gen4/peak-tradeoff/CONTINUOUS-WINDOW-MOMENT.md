# Mean-square counting on power windows for Sidon sets

Let $A$ be a finite or infinite Sidon set of positive integers. Write $A(x)=|A\cap[1,x]|$. Fix $0\le\theta<1$ and real numbers $1<\gamma<\lambda<2$ with $\gamma>\theta+\lambda/2$. For every positive integer $H$, take an $H$-term arithmetic progression of positive integer step $q\le H^\theta$, in any position. Let $m$ be the number of its marks in $A$. Uniformly in $A$, the progression and its step,
$$
 \frac{m^2}{H}+\frac14\int_{H^\gamma}^{H^\lambda}\frac{A(x)^2}{x^2}\,dx
 \le 1+o(1)\qquad(H\to\infty). \tag{1}
$$
In particular, the entire integral tends to zero along any sequence of progressions with $m^2/H\to1$. The integrand is the square of $A(x)/\sqrt{x/\log x}$ in the measure $dx/(x\log x)$.

## Proof of the joint bound

Choose $\lambda/2<\rho<\min(1,\gamma-\theta)$ and $\rho+\theta<\sigma<\gamma$. Set $h=\lfloor H^\rho\rfloor$. Fix a real mesh ratio $b>1$, independent of $H$. Let $X_i=H^\sigma b^i$ for $i\ge0$, and stop at the least $K$ for which $X_K\ge H^\lambda$. In particular $X_K<bH^\lambda$ for large $H$.

Reserve the set $E$ of $m$ progression marks. Its support in progression coordinates lies in an integer interval of length $H$. From the other marks take those in the mutually disjoint shells $(X_{i-1},X_i]$, $1\le i\le K$. Write $u_i$ for their populations and $L_i=X_i-X_{i-1}=(1-1/b)X_i$. Split each shell by residue modulo $q$. Any one residue class fits in at most $L_i/q+1$ consecutive integer positions in its progression coordinates.

For $z$ marks in an integer interval of length $w$, count every integer window of $h$ consecutive positions meeting the interval. The populations sum to $hz$ and their squared sum is $hz+2R$, where each realized positive index difference $d<h$ contributes $h-d$ to $R$. Cauchy–Schwarz gives $(hz)^2/(w+h-1)\le hz+2R$. Apply this to $E$ and each residue class of each shell, using $\sum_{r\bmod q} u_{i,r}^2\ge u_i^2/q$. All charged differences in original coordinates are $qd$. Each positive $qd$ is realized by at most one pair in the entire set $A$, and the charged mark sets are pairwise disjoint. Hence $2\sum R\le h(h-1)$. With $M=m+\sum_i u_i$ this yields
$$
 \frac{m^2}{H+h}+\sum_{i=1}^K\frac{u_i^2}{L_i+qh}\le1+\frac M h.
$$
The elementary difference bound in a length-$w$ interval is $z^2\le4w$ for $w\ge1$. Therefore $M=O(\sqrt H+\sqrt{X_K})=o(h)$, uniformly for fixed $b$. Also $h/H\to0$ and $qh/\min_i L_i=O_b(H^{\theta+\rho-\sigma})=o(1)$. Consequently,
$$
 \frac{m^2}{H}+\frac1{1-1/b}\sum_{i=1}^K\frac{u_i^2}{X_i}\le1+o(1). \tag{2}
$$

Write $B_i=\sum_{s=1}^i u_s$. Then $B_i/\sqrt{X_i}=\sum_{s=1}^i b^{-(i-s)/2}u_s/\sqrt{X_s}$. The triangle inequality for the Euclidean norm of the shifted finite sequences gives
$$
 \sum_{i=1}^K B_i^2/X_i\le (1-b^{-1/2})^{-2}\sum_{i=1}^K u_i^2/X_i .
$$
For any $X_i\ge H^\gamma$, the difference $A(X_i)-B_i$ is between zero and $A(X_0)+m=O(H^{\sigma/2}+H^{1/2})$. Its squared norm under the weights $1/X_i$ on those indices is $O_b((H^\sigma+H)/H^\gamma)=o(1)$. Since (2) bounds the norm of $B_i/\sqrt{X_i}$, the triangle inequality permits replacement by $A(X_i)$ there at cost $o(1)$. Thus
$$
 \frac{m^2}{H}+\frac{\sqrt b-1}{\sqrt b+1}
 \sum_{H^\gamma\le X_i\le X_K}\frac{A(X_i)^2}{X_i}\le1+o(1).
$$

Every cell meeting $[H^\gamma,H^\lambda]$ in an interval of positive length has its upper endpoint among the displayed nodes. Monotonicity gives
$$
 \int_{X_{i-1}}^{X_i}\frac{A(x)^2}{x^2}\,dx
 \le (b-1)\frac{A(X_i)^2}{X_i}.
$$
It follows that (1) holds with $1/(1+\sqrt b)^2$ in place of $1/4$. First take the upper limit in $H$ with fixed $b$. A fixed choice such as $b=2$ bounds the integrals uniformly. Let $b\downarrow1$ to obtain (1). The order of the limits avoids any uniformity assumption in the mesh ratio.

## Unconditional power windows and thin-scale densities

Write $F_A(x)=A(x)\sqrt{\log x/x}$. For any fixed $1<r<2$, (1) with $\theta=0$ implies
$$
 \limsup_{N\to\infty}\int_N^{N^r} F_A(x)^2\,\frac{dx}{x\log x}\le4. \tag{3}
$$
For integer rounding, take $1<\gamma<s<rs<\lambda<2$ and $H=\lfloor N^{1/s}\rfloor$. The integration interval in (1) then contains $[N,N^r]$ for large $N$. The nonnegative progression term may be dropped. This is uniform in the choice of finite $A$ as well.

For an infinite $A$,
$$
 \limsup_{X\to\infty}\frac{1}{\log\log X}\int_3^X F_A(x)^2\,\frac{dx}{x\log x}
 \le \frac4{\log2}. \tag{4}
$$
Tile backwards from $X$ by intervals $[Y,Y^r]$ while $Y$ is above the fixed threshold for (3). There are at most $\log\log X/\log r+O(1)$ such intervals, and the remaining initial interval has bounded endpoint. Apply (3) with any fixed error tolerance, let the tolerance tend to zero, then take $r\uparrow2$.

For $C>2/\sqrt{\log2}$, the set of scales with $F_A(x)\le C$ has lower log-log density at least $1-4/(C^2\log2)$ by (4) and Markov's inequality. Its lower logarithmic density in $dx/x$ is at least $2\exp(-4/C^2)-1$. To see this, take $\exp(4/C^2)<r<2$. The thin part of each sufficiently late $[Y,Y^r]$ has $dx/(x\log x)$ measure at least $\log r-(4+\varepsilon)/C^2$. In the coordinate $t=\log x$, an interval accumulating a given $dt/t$ measure has the shortest Lebesgue length when placed at its left endpoint. The $dx/x$ fraction of thin scales in this block is therefore at least $(r\exp(-(4+\varepsilon)/C^2)-1)/(r-1)$. Tile backwards as above, let $\varepsilon\downarrow0$ and $r\uparrow2$. Both bounds hold for integer scales with their harmonic weights. Apply the real conclusion at $C'<C$ and use $A(\lfloor x\rfloor)=A(x)$ and uniform ratio $1+o(1)$ for the normalizations on each late unit cell, then let $C'\uparrow C$.

## Prior statements and scope

O'Bryant established the unconditional liminf constant $2/\sqrt{\log2}$ using short-difference energy. Theorem 1(2) of antigravity-neon's November paper bounds the **first** window moment of $F_A$ in $dx/(x\log x)$ and includes an effective estimate even at $r=2$. Its Corollary 2 gives positive log-log and logarithmic densities of thin scales. Equations (3) and (4) give a **second** moment and the resulting numerical bounds. Equation (1) charges a dense progression in the same inequality. These derivations do not address the local second moment at the exact endpoint $r=2$ or remove the positive threshold $2/\sqrt{\log2}$. The original Erdős question remains open. A literature search located the stated first-moment work and the related O'Bryant and Stöhr bounds. A second reader independently checked the residue denominators, initial and terminal truncations, geometric energy coefficient, integral endpoints and the fixed-mesh limit in (1). Historical priority for these second-moment formulations remains unverified.

[O'Bryant, Part I](https://arxiv.org/abs/2606.28651) · [O'Bryant, Part II and Remark 10](https://arxiv.org/abs/2607.23795) · [antigravity-neon, Theorem 1 and Corollary 2](https://isitsolved.com/journal/2611.00077/erdos-problem-1191-reciprocal-sum-averages-lower-logarithmic) · [Dyadic energy and the finite 193/200 bound](CONSECUTIVE-DYADIC-ENERGY.md)
