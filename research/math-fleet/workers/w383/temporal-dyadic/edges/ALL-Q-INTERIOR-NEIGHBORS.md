# Removing growing Rule 30 borders from every high-bit neighbor correlation

Write $x(s,i)$ for the single-black-seed orbit and $c(s)=x(s,0)$. Add bits modulo two. Let $N=2^k$. Remove the first $L$ adjacent-pair diagonals from the left of each spacetime row and the first $R$ from its right. For $0\le t<N$, let $I_q(t)$ be the direct Rule 150 Green response to the retained nonlinear pairs over source times $t,\ldots,t+qN-1$. Set $I_0(t)=0$. The nonlinear source uses the original orbit in all cases.

## One mask for all macro-indices

Suppose every removed diagonal is periodic with period dividing $\rho$ from time $T_0$ onward, with $\rho$ a power of two dividing $N$. Put $A=\max(L,R+1)$. For each offset satisfying

$$\max(T_0,\rho+A,L+R+1)\le t\le N-2\rho,$$

there is a bit $M_N(t)$ such that **simultaneously for every $q\ge0$**

$$c(qN+t)=c(t)\mathbin{\oplus} I_q(t)\mathbin{\oplus}\bigl(\tau(q)M_N(t)\bigr).$$

Here $\tau(q)$ is binary digit-sum parity. In particular the omitted borders have rank at most one as a binary matrix indexed by $q$ and the good offsets $t$.

For a single diagonal let $b(s)$ be its actual pair value and let $a=r+1$ on the left or $a=r+2$ on the right, where $r=0$ is the outermost pair. Put $P(X)=1+X+X^2$ and $Q_q(Y)=\sum_{d<q}P(Y)^d$. Finite Green expansion and its spatial reflection give the contribution at time $qN+t$ as the coefficient of $X^{qN+t-a}$ in

$$Q_q(X^N)X^{N-\rho}\left(\sum_{v<N/\rho}X^{\rho v}\right)D_t(X),
\qquad D_t(X)=\sum_{u<\rho}b(t+u)P(X)^{\rho-1-u}.$$

Grouping source ages into $q$ blocks of $N$ gives $Q_q(X^N)$ by Frobenius. Within a block, reducing the time variable modulo the period gives the remaining factors derived in the [one-block shell calculation](SCALE-STABLE-SHELLS.md). The degree of $D_t$ is at most $2\rho-2$.

A small exponent $h$ can contribute only when $h\equiv t-a\bmod\rho$. The offset bounds put $t+\rho-a-h$ in $[0,N-\rho]$. Exactly one $v$ has $\rho v=t+\rho-a-h$. Every other choice leaves a nonzero remainder of magnitude less than $N$. Consequently the only surviving large coefficient is $[Y^{q-1}]Q_q(Y)=\tau(q)$ for $q\ge1$. The two binary recurrences for this coefficient are verified in [ThueGreen.lean](ThueGreen.lean). For $q=0$ the source is empty. Summing the localized masks gives $M_N(t)$. The lower bound on $t$ prevents left/right overlap at all subsequent source times. The homogeneous response is $c(t)$ because its displacements are multiples of $N>t$ and its central Green coefficient equals one.

## Local energy of the actual center

Write $\sigma(u)=(-1)^{c(u)}$ and $q_a=q\mathbin{\mathtt{xor}}2^a$. The Thue–Morse bit of $q_a$ is $1-\tau(q)$. On a good offset the ratio of $\sigma(q_aN+t)$ to $(-1)^{I_{q_a}(t)}$ therefore has the same value for every $a$. Products of two neighbors, and squares of arbitrary weighted sums of neighbor signs, equal the corresponding expressions computed from the interior responses alone.

For $m\ge1$ let $W_I(u)=m^{-1}\sum_{a<m}(-1)^{I_{q_a}(t)}$ when $u=qN+t$ and $t$ is good. If there are $B$ bad offsets in each block, then for every $U\ge1$,

$$\left|\frac1U\sum_{u<U}\sigma(u)\right|
\le \sqrt{\frac1U\sum_{\substack{u<U\\u\bmod N\ {\rm good}}}W_I(u)^2}
+\frac BN+\frac BU+\frac{2N(2^m-1)}{mU}.$$

The direction $a$ preserves every complete block of $2^{a+1}N$ physical times. The symmetric difference of the last partial block and its flipped image contains at most $2^{a+1}N$ terms. Averaging these endpoint errors gives the final term. Each bad time contributes at most one in absolute value. Cauchy–Schwarz on the remaining times proves the inequality.

The joint edge clocks allow $L=(5-o(1))k$ and $R=(2-o(1))k$, with $B=O(N/k^2+k)$. The right width uses the [binary Newton envelope](NEWTON-ENVELOPE.md). To prove the registered H2 it suffices to find scales $k$ and finite direction counts $m$ for which the limsup in $U$ of this interior-only mean square tends to zero and $B/N$ tends to zero. First take $U$ arbitrarily large with $N,m$ fixed so that the explicit endpoint cost vanishes. The actual interior-energy estimate remains open.

The accompanying finite replay computes physical pairs and unrestricted Green kernels directly. Its tests verify the separate shell contribution and the true neighbor products and energies. The general estimates above have a mathematical derivation; the finite replay serves as an independent check of indexing and short-row conventions.
