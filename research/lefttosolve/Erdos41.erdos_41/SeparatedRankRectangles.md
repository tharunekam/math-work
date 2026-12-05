# What separated rank blocks do to four actual sums

Suppose an infinite nonnegative integer $B_3$ sequence satisfies $a_i\le C i^3$. Cubic triple packing also gives $a_i\ge c i^3$ outside a fixed initial segment. Let $m\le n$ be positive integers, $i$ uniform on $[n,2n)$, $j$ uniform on $[m,2m)$, independently. All intervals of indices below have integer endpoints. Constants may depend on the cubic upper bound. Write $N(x)=|A\cap[0,x]|$ and $G_b(i,j)=N(b+a_i+a_j)$ for real $b$.

## The shorter-rank coordinate has a uniform large constant block

For every $1\le L\le m$ and every $b\in\mathbb R$,
$$
\Pr\{G_b(i,j+L)\ne G_b(i,j)\}
\le C\big(\sqrt{Lm/n}+L/m\big).
$$
Monotonicity gives the same conclusion about constancy on all $L+1$ entries. The bound holds on every pair of finite shells without logarithmic averaging. In particular if $m\to\infty$, $n/m\to\infty$ and $L=o(\min(m,n/m))$, the entire small-coordinate segment has one common output rank with probability tending to one, uniformly over $b$.

Let $s_j=a_{j+L}-a_j$ and $H=(Lnm^3)^{1/2}\ge1$. Counting elementary gaps at most $L$ times gives $\sum_{m\le j<2m}s_j\le L a_{3m}\le C L m^3$. Thus the exceptional starts with $s_j>H$ have proportion at most $C Lm^2/H$. At each more economical start with a rank crossing, choose $z\in A$ with $b+a_i+a_j<z\le b+a_i+a_j+H$. If $z$ differs from both inputs, the proper signed integer $a_i+a_j-z$ determines the unordered pair and $z$. There are at most $2(H+1)$ ordered possibilities over *all* the starts. The case $z=a_i$ requires $a_j<-b\le a_{j+L}$ and occurs at no more than $L$ values of $j$. The case $z=a_j$ forces $-b-H\le a_i<-b$, containing at most $C(H+1)^{1/3}$ values of $i$ by cubic packing. Dividing by $nm$ bounds the failure probability by
$$C\left(Lm^2/H+(H+1)/(nm)+L/m+(H+1)^{1/3}/n\right).$$
At the chosen $H$, the first two main terms equal $\sqrt{Lm/n}$. The last term is $O(\sqrt{Lm/n})$ as well. Nonnegative translation and positive inputs automatically remove both cancellation cases.

## Exact output rank when $n$ greatly exceeds $m^2$

Globally, the number of distinct increasing pairs of vertices of $A$ at distance at most $T\ge1$ is $O(T^{2/3})$. For near-origin pairs this follows by cubic packing. For pairs $u<v$ with $u>2T$ and $v-u\le T$, pad each pair by any of the $\gg T^{1/3}$ old vertices $x\le T$. The proper signed label $x+u-v$ is in $[-T,T]$ and determines $x,u,v$, as $x<u$. This gives the claimed tail bound, also recorded in AdaptiveRankSpanAndPairClock.md.

For any fixed $K>0$, at most $O_K(m^2)$ indices $i$ in the *entire sequence* have $a_{i+1}-a_i\le K a_{2m}$. Apart from at most twice as many outer indices, both gaps after $a_i$ and $a_{i+1}$ exceed $K a_{2m}$. Taking $K=1$, every $0\le x\le a_{2m}$ then gives simultaneously $N(a_i+x)=i$ and $N(a_{i+1}+x)=i+1$. In particular for *every* $1\le j<2m$, the four true sums in the adjacent $2\times2$ rank rectangle have output ranks $(i,i;i+1,i+1)$. Thus for $n/m^2\to\infty$ this exact pattern has proportion tending to one on every outer shell. Choosing $K>2$ also makes $a_i$ the unique nearest vertex to $a_i+x$ for all $0\le x\le a_{2m}$, since vertices below $a_i$ are strictly farther. Any fixed number of old nonnegative inputs is allowed by increasing $K$.

## Large output displacement for $m\gg n^{2/3}$

Let $D(i,j)=G_0(i,j)-i\ge0$. For $1\le k\le n$, summing $a_{i+k}-a_i$ over the outer shell gives at most $k a_{3n}\le Ck n^3$. If any $j\ge m$ gives $D(i,j)<k$, then $a_{i+k}-a_i>a_j\ge a_m\ge c m^3$, for $m$ outside the initial segment. Thus
$$
\Pr_i\{\exists j\ge m:\ D(i,j)<k\}\le C k n^2/m^3.
$$
In particular, if $m^3/n^2\to\infty$, then the sum-rank displacement tends to infinity in probability, simultaneously for all $j\ge m$. In the other direction, $\max_{m\le j<2m}D(i,j)$ counts at most the number of later vertices within $a_{2m}$ of $a_i$. Summing over all outer starts and using the global close-pair bound yields
$$
\mathbb E_i \max_{m\le j<2m}D(i,j)\le C m^2/n.
$$
The interval of exponents $n^{1/2}\lesssim m\lesssim n^{2/3}$ separates the preceding sufficient conditions. The elementary results here do not determine a transition exponent inside that range. For comparable blocks, TranslatedRankClearance.md instead proves a four-equal-output-rank pattern at typical logarithmically sampled scales. The distinction concerns the variation across two adjacent outer inputs; a constant rectangle at large ranks may have large displacement from the row index.
