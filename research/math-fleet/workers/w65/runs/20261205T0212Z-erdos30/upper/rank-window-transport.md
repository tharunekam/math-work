# Coupling physical windows to index differences

Let $a_0<\cdots<a_{K-1}$ be integer Sidon marks of diameter $N$. Put $D_{i,d}=a_{i+d}-a_i$ and $s_r=r(2K-r-1)/2$. All positive differences are distinct. A length-$t$ integer window beginning at $x$ contains $C_t(x)=\#\{i:x<a_i\le x+t\}$ marks. For integer $t\ge1$,

$$
\sum_x (C_t(x)-d)_+=\sum_i(t-D_{i,d})_+,\qquad
\sum_x\binom{C_t(x)}2=\sum_{i,d}(t-D_{i,d})_+.
$$

Indeed a window containing $c$ marks contains $(c-d)_+$ pairs of index separation $d$, and a point pair at distance $D$ occurs in $(t-D)_+$ windows. The second identity underlies the moving-window variance method; see [Carter, Hunter and O'Bryant](https://doi.org/10.1007/s10474-024-01499-8).

Fix an integer $q\ge1$. For $1\le r<K$, define the cost of a difference lying on the opposite side of the physical and rank cutoffs by

$$
P_r=\sum_{d\le r,i}(D_{i,d}-qr)_++
    \sum_{d>r,i}(qr-D_{i,d})_+.
$$

Define three quantities

$$
\begin{aligned}
B_r&=\binom{qr}{2}-qr\,s_r+N r(r+1)/2,\\
L_r&=\sum_{\substack{1\le t<qr\\t\notin\{D_{i,d}\}}}(qr-t),\\
J_r&=Nr(r+1)/2-\sum_{d\le r,i}D_{i,d}.
\end{aligned}
$$

Then $P_r=B_r-L_r-J_r$ exactly. To see this, subtract $\sum_{d\le r,i}(qr-D_{i,d})$ from $\sum_{d,i}(qr-D_{i,d})_+$. The latter sum is $\binom{qr}{2}-L_r$. Both losses are nonnegative: each order-$d$ total is at most $dN$ by summing the $d$ endpoint spans.

**Truncated increment bound.** Let $1\le h<K$, $T=q(h+1)$, and for each $d\le h$ put $D'=\min(D_{i,d},T)$, $z'=D'-qd$, $e=D_{i,d}-D'$. Let $W_{i,d}$ be the contribution of that pair to $\sum_{r=1}^h P_r$. Direct summation gives

$$
2qW_{i,d}=(z')^2+qz'+q^2\theta(1-\theta)+2q(h-d+1)e,
\qquad \theta=\{z'/q\}.
\tag{1}
$$

For $z'\ge0$ the positive terms are $z',z'-q,\ldots$ down to zero. For $z'<0$ they are $-z'-q,-z'-2q,\ldots$. Above $T$ every $r=d,\ldots,h$ contributes the extra $e$. Thus the upper truncation pays for its own overshoot. In particular,

$$
\sum_{d\le h,i}(z'+q/2)^2\le 2q\sum_{r=1}^h(B_r-L_r-J_r)+s_h q^2/4.
\tag{2}
$$

**Mixed order variance.** Put $m=(h+1)/2$, $H=h(h^2-1)/12$, and

$$
U_h=NH-\sum_{d\le h,i}(d-m)D_{i,d}.
$$

This is nonnegative by the gap-crossing covariance lemma in [the multiscale note](multi-lag-variance.md). If $T-qh/2\ge s_h/2$ (in particular, if $q=K$), then

$$
\frac{s_h(s_h^2-1)}{12}
\le
\left[2qN-q^2\left(K-\frac{3h+1}{2}\right)\right]H
+2q\sum_{r=1}^h(B_r-L_r-J_r)-2qU_h+\frac{s_hq^2}{4}.
\tag{3}
$$

For the lower bound, sort the absolute distances from $qh/2$ of all integers. The $s_h$th smallest distance is at most $s_h/2$. Before truncation, the ordered absolute distances of our $s_h$ distinct integers dominate the first $s_h$ distances in this list. Clipping a mark to $T$ cannot decrease its absolute distance below the $s_h$th distance in the list. The lower bound follows from the variance inequality for any $s_h$ distinct integers. In this argument clipping acts on the *difference labels*, not on the marks themselves.

For the upper bound expand $D'-qh/2=q(d-m)+(z'+q/2)$. The pure affine term equals $q^2(K-m)H$. The cross term contains $2q\sum(d-m)(D_{i,d}-qd)+q^2\sum(d-m)$ over the indicated pairs. Those terms equal $2q[N-q(K-h-1)]H-2qU_h-q^2H$, using $\sum_{d=1}^h(K-d)(d-m)d=(K-h-1)H$ and $\sum_{d=1}^h(K-d)(d-m)=-H$. The additional cross term from clipping is $-2q(d-m)e$ per pair. In the pure residual term, (1) contributes $-2q(h-d+1)e$, so the combined correction is $-2q(h+1-m)e\le0$. Discard the nonpositive rounding correction and the nonnegative contributions to $\sum_rP_r$ from pairs of order $d>h$. This proves (3) and justifies simultaneous use of the true diameter, the covariance inequality and the clipped variance.

**Square-root scale.** Take $q=K$, $h/\sqrt K\to a>0$ and $K-N/(K-1)=(c+o(1))\sqrt K$. A Riemann sum using the displayed exact polynomial for $B_r$ gives

$$
\frac1{K^3}\sum_{r=1}^h B_r\ \longrightarrow\
\frac{a^2}{4}+\frac{a^4}{8}-\frac{ca^3}{6}.
$$

Equivalently, $2B_r/K^{5/2}=b+b^3-cb^2+o(1)$ uniformly on $r=b\sqrt K$ with $0\le b\le a+o(1)$. Expanding the left side of (3) minus its affine $H$ term and dividing by $K^4$ gives $(2c-3a)a^3/12$. The $s_h q^2/4$ term tends to zero on this scale. Dropping all three losses yields only $c\le a+1/a$ for every $a>0$, minimized at $2$. Thus this particular combined estimate recovers the classical constant even though it fully accounts for unusually large rank gaps. It gives no contradiction for arbitrarily small positive $c$.

There is a stronger explicitly testable consequence. With $D_h^\star=\sum_{r\le h}(L_r+J_r)+U_h$, the same calculation gives

$$
c\le a+\frac1a-\frac4{a^3}\limsup_{K\to\infty}\frac{D_h^\star}{K^3}.
\tag{4}
$$

Here $c$ and $a$ denote limits along a specified family, so taking the limsup of the nonnegative losses on that family is valid.

**Comparison with the terminal cutoff.** Writing $e_d=dN-\sum_iD_{i,d}$ gives $J_r=\sum_{d\le r}e_d$ and $U_h=\sum_{d\le h}(d-m)e_d$. Consequently

$$
D_h^\star=\sum_{r\le h} L_r+\frac{h+1}{2}J_h,\qquad
J_h=\sum_{j=1}^{h-1}\binom{h-j+1}{2}(g_j+g_{K-j}),
$$

where $g_j=a_j-a_{j-1}$. In fact $\sum_{r\le h}L_r\le(h+1)L_h/2$: for each missing integer $t$, the hinge $(qr-t)_+$ is at most $(r/h)(qh-t)_+$. Thus the leading-order improvement in (4) is always dominated by the simpler terminal inequality $B_h\ge J_h+L_h+P_h$. This identifies an obstruction to extracting a new exponent or even a better leading constant by combining these scalar bounds. The local RMS estimate (2) remains a consequence involving individual rank errors; the terminal inequality alone does not state it.

For scale $a=1$, a normalized limsup $D_h^\star/K^3$ above $0.0284825$ would put $c$ strictly below $1.88607$ along the family, and the terminal inequality would already imply this conclusion. Establishing a uniform improvement requires more information on how the differences are distributed. The recent explicit diameter benchmark is [Carter, O'Bryant and Tao, *On the diameter and distribution of Sidon sets*](https://arxiv.org/abs/2610.36207).
