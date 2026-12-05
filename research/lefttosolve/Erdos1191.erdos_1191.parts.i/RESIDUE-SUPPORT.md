# Residue support in moving intervals of a Sidon set

Let $A\subseteq\mathbb N$ be an infinite Sidon set, let $A(x)=|A\cap[1,x]|$, and put $L=\liminf_{x\to\infty} A(x)\sqrt{\log x/x}$. Fix $0\le\beta<1/2$ and $\gamma<1$, and write $\theta=\max(1/2+\beta,\gamma)$. For each positive integer $m$, let $s_m(X)$ count the residue classes modulo $m$ represented in $A\cap(X^\gamma,X]$. Then

$$
\liminf_{X\to\infty}\;\min_{1\le m\le X^\beta}\frac{s_m(X)}m
\ \ge\ \frac{L^2}{8}\log\frac1\theta .
$$

## Proof

For $L>0$, choose $0<c<c'<L$ and put $F(x)=\sqrt{x/\log x}$. Take

$$
t=\lceil X^\theta(\log X)^2\rceil,\qquad K=\lfloor X/t\rfloor .
$$

We have $K\to\infty$, $Kt\sim X$, and $\log t/\log X\to\theta$. Distinct pairs of marks in increasing order give distinct positive differences, so $\binom{A(y)}2\le y$, so deleting the marks up to $X^\gamma$ removes $O(1+X^{\gamma/2})=o(F(t))$ marks. This includes the boundary case $\gamma=\theta$, since $F(t)\asymp X^{\theta/2}\sqrt{\log X}$. For all sufficiently large $X$ and all $1\le j\le K$, the remaining prefix through $jt$ therefore contains at least $cF(jt)$ marks, using $A(jt)\ge c'F(jt)$.

Retain the first $N=\lceil cF(Kt)\rceil$ remaining marks. Each prefix still has at least $cF(jt)$ marks. Let $b_j$ count the retained marks in $((j-1)t,jt]$, set $f_0=0$, $f_j=F(jt)$, and $v_j=f_j-f_{j-1}$. These increments are positive and decreasing for large $t$, by concavity of $F$ on $[6,\infty)$ and $tF'(t)\le F(t)$. With $v_{K+1}=0$, summation by parts and Cauchy–Schwarz give

$$
\sum_j v_j b_j=\sum_j(v_j-v_{j+1})\sum_{i\le j}b_i
  \ge c\sum_j(v_j-v_{j+1})f_j=c\sum_jv_j^2,
\qquad \sum_jb_j^2\ge c^2\sum_jv_j^2 .
$$

For each $m\le X^\beta$, split bin $j$ into residue counts $b_{jr}$. At most $s_m(X)$ classes can occur. Within those bins, all same-class unordered pairs have distinct positive differences divisible by $m$ and strictly less than $t$. Consequently

$$
c^2\sum_jv_j^2\le \sum_jb_j^2
\le s_m(X)\sum_{j,r}b_{jr}^2
\le s_m(X)\left(N+2\left\lfloor\frac{t-1}{m}\right\rfloor\right).
$$

The error $s_m(X)N/t\le X^\beta N/t=o(1)$ is uniform in $m$, since $N=O(\sqrt{X/\log X})$ and $\theta\ge1/2+\beta$. Concavity yields $v_j\ge tF'(jt)$ for $j\ge2$. Integrating the decreasing function $1/[u\log(tu)]$ gives

$$
\frac1t\sum_j v_j^2\ge
\frac{(1-1/\log t)^2}{4}
\log\frac{\log((K+1)t)}{\log(2t)}
\ \longrightarrow\ \frac14\log\frac1\theta
\quad\text{on the right-hand side.}
$$

Dividing the finite inequality by $t$, taking the minimum over $m$, and letting $X\to\infty$ gives the assertion with $c^2$. Let $c\uparrow L$. The case $L=0$ follows from nonnegativity. The underlying prefix estimate also gives lower bounds for the number of distinct represented multiples. [Modular difference estimate](MODULAR-DIFFERENCES.md)

## Fixed moduli and local restrictions

For a fixed $m$, take any $\beta>0$ and then let $\beta\downarrow0$. This gives
$$
\liminf_{X\to\infty}\frac{s_m(X)}m\ge
\frac{L^2}{8}\log\frac1{\max(1/2,\gamma)} .
$$
The minimum at $\beta=0$ tests only $m=1$. In particular, for every fixed $R$, the fraction of classes modulo $m$ occupied by $A\cap(R,\infty)$ is at least $L^2\log(2)/8$, by taking $\gamma=1/2$.

Every Sidon subset of the primes has $L=0$. For the product $M$ of primes up to $Y$, every prime greater than $Y$ is a unit modulo $M$. The fraction of units is $\prod_{p\le Y}(1-1/p)$, which tends to zero. Indeed, its reciprocal dominates $\sum_{n\le Y}1/n$ by expanding the finite product of geometric series. Every Sidon subset of the squares likewise has $L=0$. Modulo each odd prime $p$, there are $(p+1)/2$ square residues including zero. The Chinese remainder theorem bounds the occupied fraction modulo a product of $k$ distinct odd primes by $(2/3)^k$.

Croot, Mao, Pohoata, Sheffer and Yip give a stronger finite result for squares. Writing $\mathcal S_N=\{1^2,\ldots,N^2\}$, their Corollary 1.2 bounds every Sidon subset of $\mathcal S_N$ by $N\exp(-(\tfrac12\log 2-o(1))\log N/\log\log N)$. [A combinatorial large sieve for Sidon sets, distances, and norm forms, Corollary 1.2](https://arxiv.org/html/2606.17487v2)

The zero critical liminf for every Sidon subset of the primes also has a Lean proof using only finite bins, dyadic ranks and the divergence of the harmonic series. [Finite proof and checker receipt](DYADIC-SIEVE.md)

## Mixtures of primes and squares

The same modulus can control two different restrictions. Suppose late elements of two sets occupy at most $r$ classes modulo $m$ and $s$ classes modulo $n$, respectively. Modulo $mn$ their union occupies at most $nr+ms$ classes, because every class modulo $m$ has $n$ lifts and every class modulo $n$ has $m$ lifts. If $2Cr<m$ and $2Cs<n$, the fraction occupied by the union is less than $1/C$. The argument allows a different cutoff for each set.

For squares, one can construct the moduli without searching for primes. At $m=15$ there are six square residues. If $(k+2)|S_m|<m$, where $S_m$ denotes the square residues, put $q=2m+1$. Then $m$ and $q$ are coprime, so $|S_{mq}|\le |S_m||S_q|$. Pairing a root modulo $q$ with its negative gives $|S_q|\le m+1$. The inequality $(k+3)(m+1)\le(k+2)(2m+1)$ therefore gives $(k+3)|S_{mq}|<mq$. Iteration gives the required arbitrarily small fractions. [Constructive square moduli](W69SquareModuli.lean)

Consequently the critical liminf in Erdős 1191(i) vanishes for every Sidon set whose sufficiently large elements are each either a prime or a square. Its prime and square elements can occur in any order. The common-modulus argument gives one sequence of low-count cutoffs for the full set. [Mixed-set theorem](W69SparseUnion.lean) · [Kernel outputs and axiom audits](receipts/squares-and-unions-raw-kernel.json)

## Quantitative bound for a Sidon subset of the primes

For a Sidon set $A$ of primes,
$$
\liminf_{n\to\infty} A(n)\sqrt{\frac{\log n\,\log\log n}{n}}
\le \sqrt{\frac8{\log 2}} .
$$

Take $y=\lfloor\log X/(\log\log X)^2\rfloor$, $m=\prod_{p\le y}p$, $t=\lceil m\sqrt X(\log X)^2\rceil$ and $K=\lfloor X/t\rfloor$. Since $m\le y^y=X^{o(1)}$, we have $Kt\sim X$ and $\log t/\log X\to1/2$. Delete the primes up to $y$ and keep all remaining marks through $Kt$. Their number $N$ satisfies $N\le1+\sqrt{2X}$ by distinct positive differences, so $mN/t=o(1)$.

Put $u=\min_{1\le j\le K} A(jt)/F(jt)$ and $c=\max(0,u-y/F(t))$. Each remaining prefix through $jt$ contains at least $cF(jt)$ marks. Only unit classes modulo $m$ can occur. Applying the finite bin inequality and the harmonic-series bound for the fraction of units gives
$$
c^2\frac{\sum_jv_j^2}{t}
 \le \frac{\varphi(m)}m\left(2+\frac{mN}{t}\right)
 \le \frac{2+o(1)}{\log(y+1)} .
$$
The derivative estimate gives $\sum_jv_j^2/t\ge(\log 2)/4-o(1)$. We have $\log(y+1)\sim\log\log X$ and $u\le c+y/F(t)$, with $y\sqrt{\log\log X}/F(t)\to0$. At a minimizing integer $n=jt$ we also have $n\to\infty$ and $\log\log n\sim\log\log X$, proving the bound.

One can retain the constant in the prime product. Write $\gamma_E$ for the Euler–Mascheroni constant. Mertens' third theorem gives
$
  \frac{\varphi(m)}{m}\log(y+1)\longrightarrow e^{-\gamma_E}.
$
At the same minimizing $n=jt$, multiply the finite bin inequality by $\log(y+1)$. Since $mN/t=o(1)$, it gives $\limsup_{X\to\infty}c^2\log(y+1)\le 8 e^{-\gamma_E}/\log 2$. The discarded contribution satisfies $(y/F(t))\sqrt{\log\log X}\to0$, and $\log(y+1)\sim\log\log n$. Therefore
$
\liminf_{n\to\infty} A(n)\sqrt{\frac{\log n\,\log\log n}{n}}
\le \sqrt{\frac{8e^{-\gamma_E}}{\log 2}}.
$
[Mertens' third theorem, Theorem 26](https://terrytao.wordpress.com/2014/11/23/254a-notes-1-elementary-multiplicative-number-theory/)

The finite inequality used here is formalized as `Erdos1191Research.residue_support_bin_energy`. Replace each positive mark $a$ by $a-1$. Then $a\in((j-1)t,jt]$ exactly when $\lfloor(a-1)/t\rfloor=j-1$, as required by the Lean bin convention. This translation preserves all positive differences and permutes residue classes. The passage to the limit above is a written proof. [Lean source](W69ResidueEnergy.lean) · [Checker receipt](receipts/digit-and-residue-kernel-pass1.json)

## Sidon subsets of prime tuples

Let $H$ consist of $k\ge1$ distinct nonnegative integers. Suppose that $a+h$ is prime for every $a\in A$ and $h\in H$, with $A$ Sidon. Let $\nu_p$ count the residue classes represented by $H$ modulo $p$. If $\nu_p<p$ for every prime, define
$
 \mathfrak S(H)=\prod_p (1-\nu_p/p)(1-1/p)^{-k}.
$
Then
$
 \liminf_{n\to\infty} A(n)
       \sqrt{\frac{\log n\,(\log\log n)^k}{n}}
 \le \sqrt{\frac{8\,\mathfrak S(H)e^{-k\gamma_E}}{\log 2}} .
$

Use the same $y,m,t,K$ as in the prime case. For $a>y$ each $a+h$ is greater than $y$, so the surviving residue classes modulo $p\le y$ avoid the $\nu_p$ classes of $-H$. The Chinese remainder theorem bounds the occupied fraction modulo $m$ by
$
 \prod_{p\le y}(1-\nu_p/p)
 =\frac{\mathfrak S(H)e^{-k\gamma_E}+o(1)}{(\log y)^k}.
$
Indeed $\nu_p=k$ for every prime larger than all nonzero pairwise differences in $H$. The factors of the normalized product are then $1+O_k(p^{-2})$, so it converges to a positive finite value. Mertens' product theorem yields the displayed asymptotic. Apply the finite bin inequality with this occupied fraction, and multiply by $(\log y)^k$. The discarded marks contribute at most $(y/F(t))(\log\log X)^{k/2}=o(1)$, since $t\ge\sqrt X$ and $k$ is fixed. The same minimizing $n\in[t,Kt]$ has $\log\log n\sim\log y$. This gives the stated bound. For $H=\{0,2\}$ it gains a full factor of $\log\log n$ in the normalization outside the square root. [Kowalski, equation (1.1), for the singular series](https://people.math.ethz.ch/~kowalski/singular-series-distribution.pdf)

If $\nu_p=p$ for some prime $p$, every admissible $a$ must satisfy $a+h=p$ for some $h\in H$. In that case $A$ is finite and the displayed liminf is zero.

## A sparse Sidon set with full residue support

There is a single infinite Sidon set $B\subseteq\mathbb N$ with $B(X)=O(X^{1/3}/\log X)$ such that, for every fixed $0\le\beta<1/3$ and $\gamma<1$, all sufficiently large $X$ satisfy
$$
 \{b\bmod q:b\in B\cap(X^\gamma,X]\}=\mathbb Z/q\mathbb Z
 \qquad(1\le q\le X^\beta).
$$
In particular, the normalized counting function $B(X)\sqrt{\log X/X}$ tends to zero.

For each sufficiently large dyadic integer $M$, write
$$
 Q=Q_M=\left\lfloor\frac{M^{1/3}}{(\log M)^2}\right\rfloor,
 \qquad N=N_M=\lceil12Q\log M\rceil.
$$
We choose $N$ marks in each block $[M,2M)$. Along with full support for every $q\le Q$, require that each residue modulo each $q\le2M$ occur in the block at most $8N/q+8\log M$ times. For $q>2M$, any one residue occurs at most once.

Fix successful earlier blocks and draw the new marks successively, uniformly from the integers in the current block whose addition preserves distinctness and the Sidon property. Throughout the block, the number $n$ of existing marks is $O(N)$, since $N_M\asymp M^{1/3}/\log M$ grows geometrically along the dyadic sequence. A forbidden mark $x$ already occurs, satisfies $2x=a+b$, or satisfies $x+a=b+c$ for existing marks $a,b,c$. Thus at most $n+n^2+n^3=o(M)$ integers are forbidden. At least $3M/4$ choices remain for every history, once the starting block is sufficiently large.

Fix $q\le 2M$ and a residue $r$. There are at most $M/q+1\le3M/q$ candidates in that residue. The conditional probability of each draw landing in $r$ is therefore at most $4/q$. If $Y_i$ counts its hits through draw $i$, conditioning on past draws gives
$$
 \mathbb E e^{Y_N}\le \bigl(1+4(e-1)/q\bigr)^N
       \le \exp\bigl(4(e-1)N/q\bigr).
$$
Since $4(e-1)<8$, Markov's inequality bounds the probability of exceeding $8N/q+8\log M$ by $M^{-8}$. The chance that any cap fails is at most $3M^{-6}$, by summing over the fewer than $3M^2$ classes for $q\le2M$.

Let $\tau$ be the first draw at which any cap fails, with $\tau=\infty$ when all hold. Before this stopping time, every residue modulo every $q\le Q$ contains $O(N/q+(\log M)^2)$ existing marks. Indeed, sum the caps from earlier blocks and the current prefix. The block sizes sum to $O(N)$, the logarithms of their dyadic scales sum to $O((\log M)^2)$, and an earlier block at scale $M'$ contributes at most one mark per class when $q>2M'$.

For a prescribed $r\bmod q$, the exclusions $x+a=b+c$ with $x\equiv r\bmod q$ number at most $O(N^2(N/q+(\log M)^2))$. Fixing $a,b$ prescribes the residue of $c$. All other exclusions together number $O(N^2)$. These bounds are $o(M/q)$ uniformly in $q\le Q$, since
$$
 \frac{N^3}{M}=O((\log M)^{-3}),\qquad
 \frac{N^2Q(\log M)^2}{M}=O((\log M)^{-2}).
$$
Every specified residue has at least $\lfloor M/q\rfloor$ candidates, so at least $M/(2q)$ admissible choices in that residue remain before the first cap failure.

Fix such a residue and let $E_i$ be the event that the first $i$ draws miss it and $\tau>i$. Conditional on any history in $E_i$, the next draw hits it with probability at least $1/(2q)$. Hence $\mathbb P(E_N)\le(1-1/(2q))^N\le M^{-6}$. A union bound over at most $Q^2$ target classes, together with the cap failure bound, gives positive probability that the block obeys all caps and covers every target. Choosing one such block at each stage constructs $B$.

The block populations sum to $O(X^{1/3}/\log X)$ through $X$. For $M\le X<2M$, the preceding completed block $[M/2,M)$ lies in $(X^\gamma,X]$ and $Q_{M/2}\ge X^\beta$ for all sufficiently large $X$. This proves the asserted simultaneous coverage.
