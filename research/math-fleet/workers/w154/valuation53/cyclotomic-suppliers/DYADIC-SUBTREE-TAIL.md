# A dyadic lower bound from the supplier subtrees

Let $V$ be the ordinary supplier forest of a free $q^j$ part as in [the root calculation](PRIME-POWER-ROOTS.md), with $q$ an odd prime, $X=2^L$ and $u=1/X$. For a vertex $v$, write $T_v$ for its subtree, including $v$, and $W(S)=\prod_{w\in S}(1+1/w)$. We use the already established identities

$$
vW(T_v)=2^{K_v},\qquad h_v=K_v-L\ge1,\qquad
W=W(V)=\frac{1+u}{1+u^q}.
$$

Put $U=\sum_{v\in V}2^{-h_v}$ and $N=|V|$. All quantities below are exact. Since $v<2^{K_v}$, the product expansion gives $W\ge1+\sum_v1/v>1+uU$. Thus $U<1$.

## The lower bound and its binary digits

List ancestors before descendants. In the telescoping expansion of $W-1$, the summand at $v$ is

$$
\frac1v\prod_{w\text{ earlier}}(1+1/w)
=2^{-K_v}W(T_v)\prod_{w\text{ earlier}}(1+1/w)
\le 2^{-K_v}W.
$$

The earlier vertices are disjoint from $T_v$. Summing yields

$$
U\ge T:=\frac{W-1}{uW}
=\frac{1-u^{q-1}}{1+u}.
$$

For $q=3$ the threshold is $1-u$. For $q\ge5$ it is strictly larger, since $T-(1-u)=(u^2-u^{q-1})/(1+u)>0$.

Carry any pair of equal dyadic exponents $h,h$ to $h-1$. This preserves $U$ and strictly reduces both the number and the sum of its exponents. No carry can reach zero, since $U<1$. The final exponents give the unique finite binary expansion of $U$. At $U\ge1-2^{-L}$ the first $L$ binary digits are all one, including equality when the expansion ends at $L$. For $q\ge5$ there is also at least one later digit. Consequently

$$
\begin{aligned}
q=3 &: \quad N\ge L,\quad \sum_v h_v\ge L(L+1)/2,\\
q\ge5 &: \quad N\ge L+1,\quad \sum_v h_v\ge (L+1)(L+2)/2.
\end{aligned}
$$

If the whole forest is a single chain, the earlier vertices together with $T_v$ exhaust $V$ in each summand, so $U=T$. Along such a chain the positive local exponents make $K_v$ strictly increasing from leaf to root. The finite binary expansion therefore describes the ranks exactly. It consists of $h=2tL+i$ for $1\le i\le L$ and $0\le t\le(q-3)/2$, by the geometric expansion $T=(1-u)(1+u^2+\cdots+u^{q-3})$.

## Two disjoint forced subtrees

Mark each vertex independently with probability $y_v=1/(v+1)$. Let $m$ count the marked vertices with no marked strict descendant. A finite forest contains a mark exactly when $m>0$. A particular $v$ contributes to $m$ with probability $y_v/W(T_v\setminus\{v\})=2^{-K_v}$. Therefore

$$
u(U-T)=\mathbb E[m]-\Pr(m>0)=\mathbb E[(m-1)_+].
$$

Suppose $A=(2X-1,4X-3)$ and $B=(p_3,\dots,p_d)$, where $p_i=1+2^{i-2}(4X-1)$, are the two disjoint forced paths, for $d\ge4$. Each is a full subtree. The leaf plus one is a power of two, and at every subsequent step the vertex plus one is twice its predecessor. There are no further children in these paths. Their mark probabilities are $\alpha u$ and $\beta u$ with $\alpha=3/4$, $\beta=1/4-2^{-d}$, by telescoping each path product. The two events are independent. In the union of the paths, $(m-1)_+$ is one exactly when both paths have marks. Such minimal marks retain their status after including the other vertices, since both subtrees contain every descendant.

Let $R=V\setminus(A\cup B)$. The increase in $(m-1)_+$ is at most

$$
\sum_{v\in R}\ \sum_{w\in V\setminus\{v\}}
\boldsymbol{1}_{v\text{ marked}}\boldsymbol{1}_{w\text{ marked}}.
$$

Indeed the increase vanishes if there is at most one mark in total. Otherwise it is at most the number of new marks, and every new mark has a distinct marked partner. Now $y_v=2^{-K_v}W(T_v\setminus\{v\})\le Wu\,2^{-h_v}$. The ranks on $A\cup B$ have weight $1-2^{-d}$, so the remaining weight is less than $2^{-d}$. Taking expectations gives

$$
\alpha\beta u\ \le U-T\ \le(\alpha\beta+W^2 2^{-d})u.
$$

Already $d=4$ suffices when $X\ge32$. In that case $\alpha\beta=9/64$. Using $W<33/32$ and $0\le (T-1+u)/u<u\le1/32$ shows

$$
\tfrac18<\frac{U-1+u}{u}
<\frac1{32}+\frac9{64}+\frac1{16}\left(\frac{33}{32}\right)^2
<\tfrac14 .
$$

Thus the finite binary expansion of $U$ contains exponents $1,\dots,L$, followed by $L+3$ and at least one further exponent of size $L+4$ or larger. This proves $N\ge L+2$ and $\sum_v h_v\ge L(L+1)/2+2L+7$. Taking $d=30$ in the sharper inequality localizes the residual digit weight within $W^2 2^{-30}$ of $(3/4)(1/4-2^{-30})$, after subtracting $(T-1+u)/u$.

## Size of the underlying integer

All ordinary primes in the part occur in $n$. Each $v=2^{L+h_v}/W(T_v)>2^{L+h_v}/(1+u)$. The elementary bounds from the first section give, for $L\ge2$,

$$
n>\left(\frac{2^L}{1+2^{-L}}\right)^L 2^{L(L+1)/2}
>2^{L^2+L(L+1)/2-1}\ge2^{3L^2/2}.
$$

For the middle inequality, the binomial expansion is bounded above by the finite geometric sum with ratio $L/2^L\le1/2$, hence $(1+2^{-L})^L<2$. In the twin-chain case $L\ge5$ the same proof uses ratio $(L+2)/2^L\le1/2$ and gives $n>2^{(3L^2+9L)/2+6}$. These conclusions apply conditionally at whatever independently proved $L$ bound is available. In particular $L\ge2\cdot10^{11}$ gives $n>2^{6\cdot10^{22}}$.

Run `python verify_dyadic_tail_marks.py` for an exact finite replay of the identities, the strict cutoffs and the binary carry argument. The replay also tests small branching forests with composite vertex values. Positivity and the subtree identity suffice for those checks.
