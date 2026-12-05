# Large gaps on every sufficiently wide moving rank interval

Let $f(0)<f(1)<\dots$ have a $B_3$ image in the nonnegative integers. Equal triple sums, with repetitions allowed, determine the same unordered triple. Write $r_i=i+1$ and $g_i=f(i+1)-f(i)$. For each $K\ge0$ the threshold $q_0(K)=12192768(216K+1)^3+640$ is independent of $f,m,N$ and has the property that $q\ge q_0(K)$, $m\ge1$ and $m2^q\le N$ imply

$$
 \sum_{\substack{m\le i<N\\g_i>K r_i^2}}\frac{g_i}{r_i^3}
 \ \ge\ \frac{q}{486\cdot6612480},\qquad
 \sum_{\substack{m\le i<N\\g_i>K r_i^2}}\frac{g_i^2}{r_i^5}
 \ \ge\ \frac{Kq}{486\cdot6612480}.
$$

The bound holds on moving rank intervals, uniformly in the location and in the sequence. Taking arbitrarily large internal thresholds gives divergence of the logarithmic square mean even after restricting the sum to gaps above a prescribed fixed threshold.

## Integer form

The Lean source asserts the existence of an integer $T>0$ with

$$
 qT\le6612480\sum_{\substack{m\le i<N\\g_i>K r_i^2}}
        \left\lfloor\frac{486Tg_i}{r_i^3}\right\rfloor .
$$

Replacing each floor by its argument and dividing by $T$ gives the real inequality. The square version uses $486Tg_i^2/r_i^5$.

1. **MovingRankGap.window** uses the height at one initial rank. Suppose $f(m)<(Rm)^3$. Set $h=54K+1$, $L=127008h^3+4$, $d=2L+4$, and $\operatorname{lower}(h,R)=4h16^L R$. Choose $c$ with $9(\operatorname{lower}(h,R)+1)\le2^c$. Every $q\ge2(c+d)$ admits a certificate with coefficient $206640$. Start the previously checked cube-scale tiling at $Rm$. For $b=\lfloor(q-c)/d\rfloor$, its terminal cube-root height $E$ satisfies $9(E+1)\le m2^q$. The bound $N+1\le9(\lfloor f(N)^{1/3}\rfloor+1)$ places that family below the terminal value $f(N)$. Euclidean division gives $q\le6bL$. The prior tail bound $bLT\le34440\sum\lfloor486Tg_i/r_i^3\rfloor$ gives the result. A common cap $f(i)\le(D(i+1))^3$ permits $R=2D+1$ uniformly.
2. **MovingRankTransfer.shift** uses $u(i)=f(m+i)-f(m)$. Translation preserves triple uniqueness. For $i\ge m$ we have $r_{m+i}\le2r_i$, and the gaps agree. A source gap above $4Kr_i^2$ therefore exceeds $K r_{m+i}^2$ in the target coordinates. Replacing $T$ by $8T$ preserves each integer-summand lower bound. An injection of rank/token pairs gives the weighted inequality without accumulating floor errors.
3. **MovingRankSurge.surge** handles a large initial increment. Suppose $f(2m)-f(m)\ge(4K+8q)m^3$. The first $m$ gaps telescope. Each discarded gap is at most $K(2m)^2$, with combined contribution at most $4Km^3$. Set $T=(2m)^3$. Every remaining integer summand is at least its unnormalized gap, and $qT=8qm^3$.
4. **UniformMovingRankTail.uniform** takes $t=\lfloor q/16\rfloor$, $R=512(t+1)$, $h=54(4K)+1$, $A=\operatorname{lower}(h,1)$. Since $h\le L\le2^L$, one has $4608(A+1)\le2^{5L+16}$. Thus $t\ge6L+16$ gives $t+1\le2^t$ and $4608(A+1)\le2^t$, and hence $9(\operatorname{lower}(h,R)+1)\le2^{2t}$. If $u(m)<(Rm)^3$, apply Step 1 with $c=2t$, width $8t$, upper rank $m2^{8t}$ and threshold $4K$. The translated interval fits inside the original interval because $8t+1\le q$. Step 2 changes the cutoff to $8T$, and $q\le32t$ gives the factor $32\cdot206640=6612480$. If $u(m)\ge(Rm)^3$, the bound $4K+8q\le R\le R^3$ gives the hypothesis of Step 3. Multiplying the integer summands by $K$ gives the square estimate term by term.

The exact cubic threshold and both moving-interval integer inequalities are audited in polynomial-moving-tail-check.json. Choosing $K$ of order $q^{1/3}$ shows that these gaps collectively contribute at least a constant times $q$ even as the normalized threshold grows. The square-moment lower bound correspondingly grows at least as $q^{4/3}$.

This condition applies to every infinite $B_3$ sequence. It leaves the original Erdős 41 existence question open.
