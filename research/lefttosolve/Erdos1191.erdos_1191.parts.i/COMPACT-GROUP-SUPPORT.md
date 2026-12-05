# Compact-group support forced by positive critical liminf

Let $A\subseteq\mathbb N$ be Sidon, write $A(x)=|A\cap[1,x]|$, and suppose $L=\liminf_{x\to\infty} A(x)\sqrt{\log x/x}>0$. Let $G$ be a compact Hausdorff abelian group with normalized Haar measure $\lambda$, and let $g\in G$ generate a dense cyclic subgroup. Put
$$
E=\bigcap_{R\ge1}\overline{\{ag:a\in A,\ a>R\}}.
$$
There is a probability $P=f\lambda$ supported on $E$ with
$$
\int_G f^2\,d\lambda\le\frac{8}{L^2\log 2},
\qquad
\lambda(E)\ge\frac{L^2\log 2}{8}.
$$
In particular, the same constants hold on the Bohr compactification of $\mathbb Z$.

## Weighted measures on bins

Take an integer $t\to\infty$, $K=\lfloor t/(\log t)^2\rfloor$, and $F(x)=\sqrt{x/\log x}$. Set $f_0=0$, $f_j=F(jt)$, $v_j=f_j-f_{j-1}$ for $1\le j\le K$, and $v_{K+1}=0$. Write
$$
\nu_j=\sum_{\substack{a\in A\\(j-1)t<a\le jt}}\delta_{ag},
\quad V_t=\sum_j v_j^2,\quad B_t=\sum_jv_j\nu_j(G),
\quad P_t=B_t^{-1}\sum_jv_j\nu_j.
$$
The total number $M=A(Kt)$ is $O(\sqrt{Kt})=o(t)$, since $\binom M2\le Kt$. For each $0<c<L$, all large $t$ satisfy $A(jt)\ge cf_j$ for every $j$. The increments $v_j$ are positive and decreasing, by concavity of $F$ on $[6,\infty)$ and $tF'(t)\le F(t)$. Summation by parts gives
$$
 B_t=\sum_j(v_j-v_{j+1})A(jt)\ge c\sum_j(v_j-v_{j+1})f_j=cV_t.
$$
For $j\ge2$, $v_j\ge tF'(jt)$. Integrating the resulting decreasing summand $1/[j\log(jt)]$ yields
$$
\frac{V_t}{t}\ge\frac{(1-1/\log t)^2}{4}
 \log\frac{\log((K+1)t)}{\log(2t)}
=\frac{\log 2}{4}+o(1).
$$
These estimates depend only on the scalar counts. [Modular difference estimate](MODULAR-DIFFERENCES.md)

## Haar measure and the difference bound

Take any nonnegative $h\in C(G)$ with $\int h\,d\lambda=1$. The continuous autocorrelation $k(y)=\int h(z)h(z-y)\,d\lambda(z)$ is even, nonnegative, and has integral one. Write $(\nu*h)(x)=\int h(x-y)\,d\nu(y)$. Cauchy–Schwarz and expansion of the squares give
$$
B_t^2\|P_t*h\|_2^2\le V_t\sum_j\|\nu_j*h\|_2^2
\le V_t\left(M\|h\|_2^2+2\sum_{1\le d<t} k(dg)\right).
$$
The diagonal pairs give the term involving $M$. Every positive difference from two points of one bin is strictly smaller than $t$, and each difference occurs for at most one ordered pair in all the bins. The nonnegativity of $k$ permits summation over every $d<t$.

The Cesàro averages of the point masses $\delta_{dg}$ converge weak-* to $\lambda$. Indeed, translation by $g$ changes each average by a signed measure of total variation $O(1/t)$. Every cluster probability is invariant under $g$, then under the entire group by density and continuity, hence equals Haar measure. Thus $\sum_{1\le d<t}k(dg)=t+o_h(t)$, which gives
$$
\limsup_{t\to\infty}\|P_t*h\|_2^2\le \frac8{L^2\log2}
$$
by letting $c\uparrow L$.

Take any weak-* cluster probability $P$ of the $P_t$, using a subnet if necessary. Along this subnet $P_t*h\to P*h$ uniformly for each fixed $h$, since the translates $h(x-\cdot)$ form a compact family in the uniform norm on $C(G)$. Therefore the same $L^2$ bound holds for $P*h$. Take a continuous, nonnegative approximate identity of integral one indexed by shrinking neighborhoods of the identity. For each $u\in C(G)$ and these kernels $h_U$, we have $\int u(x)(P*h_U)(x)\,d\lambda(x)\to P(u)$ by uniform continuity of $u$. Cauchy–Schwarz gives $|P(u)|\le\sqrt{8/(L^2\log 2)}\,\|u\|_2$. Density of $C(G)$ in $L^2(\lambda)$ and Hilbert space representation give the asserted density.

For each fixed integer $R$, the total normalized weight of marks up to $R$ is at most $A(R)v_1/B_t\to0$. The closed set $\overline{\{ag:a\in A,\ a>R\}}$ consequently has $P$-measure one, by weak-* upper semicontinuity of the mass of a closed set. Taking the countable intersection gives $P(E)=1$, and $1=(\int_E f\,d\lambda)^2\le\lambda(E)\int f^2\,d\lambda$.

## Common limits

Writing $Q_x=A(x)^{-1}\sum_{1\le a\le x,\ a\in A}\delta_{ag}$, summation by parts expresses $P_t$ as the convex combination of $Q_{jt}$ with weights $(v_j-v_{j+1})A(jt)/B_t$. If the ordinary prefix measures converge, their limit thus satisfies the same bound. Along a subsequence of $t$, it suffices that, for each continuous test function, the prefix averages converge to its proposed limit uniformly over $1\le j\le K$.

Choosing $G=b\mathbb Z$, the Bohr compactification, produces one cluster probability for all compact monothetic quotients. Its pushforward on each quotient has the same density bound, since lifting a test function through a continuous surjective homomorphism preserves its Haar $L^2$ norm. The common subnet is independent of the quotient. [Universal property of the Bohr compactification](https://pageperso.lis-lab.fr/jean-paul.gauthier/papers/145.pdf#page=32)

## Differences that are return times

Let $A\subseteq\mathbb N$ be Sidon, let $L=\liminf_{x\to\infty} A(x)\sqrt{\log x/x}>0$, and fix a tail cutoff $R\ge0$. Fix $0\le\alpha<1/2$. For each sufficiently large integer $t$, put
$$
 K=\left\lfloor t^{1-2\alpha}/(\log t)^2\right\rfloor,\qquad
 D_t=\{b-a: a,b\in A,\ R<a<b\le Kt,\ b-a<t\}.
$$
Let $T$ preserve a probability measure $\mu$, and let $W$ be measurable with $w=\mu(W)>0$. Write $c_W(d)=\mu(W\cap T^{-d}W)$ and $R_W=\{d\ge1:c_W(d)>0\}$. The following estimates hold uniformly over the systems and sets $W$ with $w\ge t^{-\alpha}$, even when they vary with $t$.
$$
 \frac{|D_t\cap R_W|}{tw}
 \ \ge\ \frac{1}{tw^2}\sum_{d\in D_t}c_W(d)
 \ \ge\ \frac{L^2}{8}\log(2-2\alpha)-o(1).
$$

Let $b_j$ count tail marks in $((j-1)t,jt]$, and let $M=\sum_{j\le K}b_j$. The distinct positive differences of these marks give $M=O(\sqrt{Kt})=O(t^{1-\alpha}/\log t)$. For $F(x)=\sqrt{x/\log x}$, put $f_0=0$, $f_j=F(jt)$, and $v_j=f_j-f_{j-1}$. For any $0<c<L$, the tail prefix counts through $jt$ are at least $cf_j$ for all large $t$. Summation by parts against the decreasing increments $v_j$ and Cauchy–Schwarz give $\sum b_j^2\ge c^2\sum v_j^2$. The derivative estimate $v_j\ge tF'(jt)$ for $j\ge2$ gives $\sum v_j^2/t\ge\frac14\log(2-2\alpha)-o(1)$. [Prefix and derivative estimates](MODULAR-DIFFERENCES.md)

In each bin sum the indicators $Y_j=\sum_a \mathbf1_W\circ T^a$ over its tail marks. Then $\int Y_j^2\,d\mu\ge w^2 b_j^2$. On expansion the diagonal contributes $wb_j$, and each pair $a<b$ contributes $2c_W(b-a)$, by invariance under $T^a$. All these positive differences are distinct across all bins and belong to $D_t$. Thus
$$
 2w|D_t\cap R_W|\ \ge\ 2\sum_{d\in D_t}c_W(d)
 \ \ge\ w^2\sum_j b_j^2-wM .
$$
Divide by $tw^2$, use $M/(tw)=O(1/\log t)$, and let $c\uparrow L$. For each fixed $w>0$, the same argument with $K=\lfloor t/(\log t)^2\rfloor$ gives the constant $L^2\log(2)/8$, since $M/(tw)\to0$ for this $w$.

If $S\subseteq\mathbb Z$ has upper Banach density $\delta>0$, there is such a system with $w=\delta$ and $R_W\subseteq S-S$. Choose intervals $I_i$ of lengths tending to infinity along which the density of $S$ tends to $\delta$. In the binary shift let $z=\mathbf1_S$, $(Tx)(k)=x(k+1)$, and $W=\{x:x(0)=1\}$. A weak-* subsequential limit of $|I_i|^{-1}\sum_{r\in I_i}\delta_{T^r z}$ is shift invariant, by the endpoint error $2/|I_i|$, and gives $W$ mass $\delta$. Both $W$ and $W\cap T^{-d}W$ are clopen. A positive limiting mass for the second set therefore requires some $r,r+d\in S$, as asserted. In particular, for $K=\lfloor t/(\log t)^2\rfloor$,
$$
 \liminf_{t\to\infty}\frac{|D_t\cap(S-S)|}{t}
 \ \ge\ \frac{\delta L^2\log 2}{8}.
$$

## A sparse Sidon set equidistributed in the Bohr compactification

There is an infinite Sidon set $B\subseteq\mathbb N$ with $B(X)=O(X^{1/3}/\log X)$ having the following three properties.

- The ordinary empirical measures of $B\cap[1,X]$ converge weak-* to Haar measure on $b\mathbb Z$. The empirical measures of its successive dyadic blocks have the same limit.
- For every fixed $0\le\beta<1/3$ and $\gamma<1$, the marks in $(X^\gamma,X]$ represent every residue modulo every $q\le X^\beta$ for all sufficiently large $X$.
- The number $D_B(t)$ of represented positive differences at most $t$ is $O(t/(\log t)^2)$. In particular $B-B$ contains no nonempty Bohr-open subset of $\mathbb Z$.

Thus every tail of $B$ is dense in $b\mathbb Z$, while $B(X)\sqrt{\log X/X}\to0$.

### Spacing and residue coverage

Use the balanced dyadic construction with $M=2^j$, $Q=\lfloor M^{1/3}/(\log M)^2\rfloor$, and $N=\lceil12Q\log M\rceil$ marks per block $[M,2M)$. At each draw choose uniformly among the distinct Sidon extensions, with the additional requirement that the new mark have distance greater than $M^{2/3}$ from every earlier mark, including those in earlier blocks. The number $n$ of earlier marks is always $O(N)$, because the block populations grow geometrically. [Balanced dyadic construction](RESIDUE-SUPPORT.md)

The spacing rule excludes at most $n(2M^{2/3}+1)=O(M/\log M)$ additional choices globally. Within any class modulo $q\le Q$ it excludes $O(n(M^{2/3}/q+1))=o(M/q)$ choices, uniformly in $q$. Global Sidon exclusions number $O(n^3)=O(M/(\log M)^3)$, so at least $3M/4$ choices remain for all sufficiently large blocks and every history.

For $q\le 2M$ each class has conditional probability at most $4/q$ on every draw, so the probability any block count exceeds its cap $8N/q+8\log M$ is $O(M^{-6})$ by the exponential moment bound. Until the first cap failure, summing earlier caps and the current prefix gives $O(N/q+(\log M)^2)$ existing marks per residue, for every $q\le Q$. The forbidden choices in any such class that solve $x+a=b+c$ therefore number $O(N^2(N/q+(\log M)^2))=o(M/q)$. The other Sidon exclusions total $O(N^2)=o(M/q)$. Together with spacing, every target class still has at least $M/(2q)$ eligible choices up to the stopping time. The chance of missing one designated target while all caps hold is at most $\exp(-N/(2q))\le M^{-6}$. Thus the probability of any cap or coverage failure is $O((1+Q^2)M^{-6})=o(1)$. All these bounds hold for every successful choice of previous blocks. [Residue estimates and stopping-time proof](RESIDUE-SUPPORT.md)

### Fourier estimates in each block

Write $e(\alpha)=\exp(2\pi i\alpha)$ and $X_i$ for the $i$-th selected mark in the block. At every draw the conditional uniform law on the eligible integers differs from the uniform law on the whole block by $O(1/\log M)$ in total variation, by the global exclusion bounds. Apply this to the functions
$$
H_{s,\alpha}(x)=\mathbf1_{x\le s}e(\alpha x),\qquad M\le s<2M.
$$
For each fixed $s,\alpha$, subtract the conditional expectations through the $N$ draws. The resulting real and imaginary martingale differences are bounded by two. Azuma's inequality gives a probability at most $4\exp(-N\eta^2/16)$ that the modulus of their complex average exceeds $\eta$. Take $\eta=(\log M/N)^{1/4}$. The union bound over all integer cutoffs $s$ and the $M^2$ equally spaced frequencies on the circle still gives failure probability $o(1)$, since $N\eta^2/\log M\to\infty$.

Both the empirical and the uniform-block averages of $H_{s,\alpha}$ are $O(M)$-Lipschitz in $\alpha$, uniformly in $s$. Interpolating from the grid and restoring the conditional expectations gives, with probability $1-o(1)$,
$$
\sup_{s,\alpha}\left|
 \frac1N\sum_{i=1}^N H_{s,\alpha}(X_i)
 -\frac1M\sum_{x=M}^{2M-1} H_{s,\alpha}(x)
\right|\le \eta+O(1/\log M+1/M).
$$
This event and all the cap and coverage conditions have a simultaneous realization in every sufficiently large block. Pick one such realization inductively.

For each fixed $\alpha\ne0$ in $\mathbb R/\mathbb Z$, the uniform-block partial sums divided by $M$ have modulus at most $2/(M|1-e(\alpha)|)$. Thus the selected partial sums divided by $N$ tend to zero uniformly in the position within the block. Completed blocks have the same estimate. For $M\le X<2M$ the preceding block alone provides $\asymp N$ marks and the total number through the current block is $O(N)$. Summing the completed blocks and the current prefix shows that the character average on $B\cap[1,X]$ tends to zero. This holds for every nontrivial character of $b\mathbb Z$ on the same deterministic set. Characters span a uniformly dense subalgebra of the continuous functions there, giving both stated weak-* limits. Every nonempty open subset has positive Haar measure and therefore meets every tail.

The preceding completed block $[M/2,M)$ lies in $(X^\gamma,X]$ and its modulus cutoff exceeds $X^\beta$ eventually, which gives the moving residue coverage. Finally, for any two marks $u<v$, the spacing test gives $v-u\ge(v/2)^{2/3}$. It applies in the block of $v$ when the pair straddles two blocks, and when the later of the two draws is made for a pair in one block. A difference at most $t$ therefore uses only marks at most $2t^{3/2}$. Hence $D_B(t)\le\binom{B(2t^{3/2})}{2}=O(t/(\log t)^2)$. Every nonempty Bohr-open subset of $\mathbb Z$ is syndetic, by compactness and density of the integer translates, and has positive lower asymptotic density. This proves the assertion about $B-B$.
