# An integer endpoint-count criterion equivalent to Erdős 1191(i)

Let $A\subseteq\mathbb N_0$ be Sidon and write $A(x)=|A\cap[0,x]|$. For a represented difference $d>0$, denote its unique lower endpoint by $b_d$. If $A$ is perfect this is the entire sequence $b_d=a_d-d$ appearing in Erdős 1194. Write
$$
 L_A=\liminf_{x\to\infty} A(x)\sqrt{\log x/x},\qquad
 P(X,N)=|\{1\le d\le N:d\ {\rm represented},\ b_d\le X\}|.
$$
Throughout this note the lower-endpoint cutoff $X$ applies to the first $N$ differences as a group. The separate condition $b_d\le d^\beta$ was studied in the [frequency theorem](NEAR-MINIMAL-ENDPOINTS.md).

For $k\ge1$, put $N=2^{4k}$ and $P_j=P(2^j,N)$. The following are equivalent for every Sidon $A$:
$$
 \begin{aligned}
 &L_A=0,\\
 &\liminf_{k\to\infty}\frac{k}{2^{6k}}\sum_{j=k}^{2k}2^{2k-j}P_j^2=0,\\
 &\forall d,K\ge1\ \exists k\ge K\ \exists j\in[k,2k]:
       \quad d\,k^2 P_j^2\le 2^{4k+j}.
 \end{aligned}
$$
Consequently the universal assertion in Erdős 1191(i) is equivalent to either of the last two statements restricted to **perfect difference sets**. Each test on such a set reads only the lower endpoints of differences $1,\ldots,2^{4k}$. The equivalent universal assertion remains open.

## Counting marks via lower endpoints

For integers $1\le X\le N$, put $a=A(X),m=A(N)$ and $c=|A\cap(N,N+X]|$. Each pair with lower mark at most $X$ and upper mark in $(X,N]$ contributes a different counted positive gap. Each counted pair has upper mark at most $N+X$. Hence
$$
 a(m-a)\le P(X,N)\le a(m+c),\qquad |P(X,N)-am|\le 6X. \tag{1}
$$
Indeed every interval of span $X$ contains at most $1+\sqrt{2X}$ marks by counting its positive gaps. Thus $a\max(a,c)\le(1+\sqrt{2X})^2<6X$. The same argument holds for real $X\ge1$.

Write $T_k=(k/N)\sum_{j=k}^{2k}P_j^2/2^j$ and $B_k=\sum_{j=k}^{2k}A(2^j)^2/2^j$. The triangle inequality and (1) give
$$
 \left|\sqrt{T_k}-\sqrt{(km^2/N) B_k}\right|
    \le 6\sqrt{2k}\,2^{-k}. \tag{2}
$$
This uses $\sum_{j=k}^{2k}2^j<2^{2k+1}$. There is an absolute bound on $B_k$. In the [finite square-window inequality (2)](CONTINUOUS-WINDOW-MOMENT.md), use empty distinguished set, step one, lower limit $2^k$, upper limit $2^{2k+1}$ and window width $2^k$. The terminal population is $O(2^k)$ by the interval bound. Monotonicity gives $A(2^j)^2/2^j\le2\int_{2^j}^{2^{j+1}} A(t)^2/t^2\,dt$. Removing or adding the mark zero changes the resulting uniform bound by at most a constant factor and an absolute additive constant.

If $L_A=0$, there are arbitrarily large $k$ with $kA(2^{4k})^2/2^{4k}$ tending to zero. Round a thin $x$ down to the nearest $2^{4k}$, changing $x$ by less than a factor of sixteen. Equation (2) gives $T_k\to0$ along that sequence. Also
$$
 \min_{k\le j\le2k}\frac{k^2P_j^2}{N2^j}\le\frac{k}{k+1}T_k.
$$

Conversely, suppose $L_A>0$ and fix $0<c<L_A$. At all sufficiently large scales $A(t)\ge c\sqrt{t/\log t}$. Then
$$
 km^2/N\ge c^2/(4\log2),\qquad
 B_k\ge\frac{c^2}{\log2}\sum_{j=k}^{2k}\frac1j .
$$
In particular $\liminf T_k\ge L_A^4/(4\log2)$ by (2). For the single-checkpoint form the relative error in replacing $P_j$ by $A(2^j)m$ is $O_c(k\,2^{-k})$ uniformly in $k\le j\le2k$, by (1) and the same lower bounds. It follows that
$$
 \liminf_k\ \min_{k\le j\le2k}\frac{k^2P_j^2}{N2^j}
 \ge \frac{L_A^4}{8(\log2)^2}.
$$
Thus positive $L_A$ rules out both empirical conclusions. Cilleruelo and Nathanson's Theorem 1 transfers a Sidon set with positive $L_A$ to a perfect difference set with positive lower density in the same normalization: their count dominates $A(x/3)-\omega(x)$ for any prescribed $\omega(x)\to\infty$, and one may take $\omega(x)=\log(2+x)$. This proves the asserted restriction to perfect rulers. [Cilleruelo and Nathanson, *Perfect difference sets constructed from Sidon sets*](https://arxiv.org/abs/math/0609244) · [Erdős 1191](https://www.erdosproblems.com/1191) · [Erdős 1194](https://www.erdosproblems.com/1194).

## Fixed exponents and a common thin subsequence

If $L_A>0$, (1) gives, for every $0<\beta<1$,
$$
 \liminf_N\frac{(\log N)P(N^\beta,N)}{N^{(1+\beta)/2}}\ge L_A^2/\sqrt\beta .
$$
If $L_A=0$, there is one sequence $N_i\to\infty$ along which that normalized count tends to zero for Lebesgue-almost every $\beta\in(0,1)$ simultaneously. To see this choose the preceding thin $N_i=2^{4k_i}$ so that $\sum_i A(N_i)^2\log N_i/N_i<\infty$. For fixed $b\in(0,1)$ a change of variable gives
$$
 \int_b^1 (\log N_i)\frac{A(N_i^\beta)^2}{N_i^\beta}\,d\beta
   =\int_{N_i^b}^{N_i}\frac{A(t)^2}{t^2}\,dt=O_b(1).
$$
The last interval is covered by a bounded number of windows of the form $[Y,Y^2]$. Multiply by the square of the thin outer density, sum in $i$ and apply Tonelli. The normalized products from (1) tend to zero almost everywhere. The normalized error in (1) is at most $6(\log N_i)N_i^{(\beta-1)/2}$, tending to zero for each fixed $\beta<1$. Take a countable union of bands to obtain the common subsequence claim.

The argument uses the earlier Sidon square-window estimate and the published density transfer. It proves an alternative criterion for the original conjecture and gives quantitative implications in both directions. Proving the universal endpoint estimate would resolve Erdős 1191(i). The endpoint count, normalization, common-subsequence argument and integer exponents received an independent mathematical read. An exhaustive replay of (1) on all Sidon subsets of $[0,10]$, for every $1\le X\le N\le14$, passed 33,285 parameter cases.
