# Representation moments and exact spikes of the base-four set

Use the set $S=U\cup Y$ from [the construction](base-four-construction.md), where $Y=2U+E$ and $E=\{4^j:j\ge0\}$. Write $r_A$ for ordered two-sum counts. For each fixed real $p\ge1$,
\[
 \sum_{0\le n<N} r_S(n)^p
   =\Theta_p\!\left((\log N)^{2p}N^{\log_4(2+2^p)}\right).
\]
Here and below logarithmic growth estimates concern $N\to\infty$. In particular, for the staircase $b(n)=2(\lfloor\log_4 n\rfloor+1)$ with $b(0)=2$,
\[
 \sum_{n<N}|r_S(n)-b(n)|^2
   =\Theta\!\left((\log N)^4 N^{\log_4 6}\right).
\]

To prove the moment bounds put $N=4^m$ and $C_p=2+2^p$. If $w<4^m$ has only the digits $0,1,2$ and has $\ell$ ones, then $r_U(w)=2^\ell$ by digitwise addition without carries. A digit equal to 3 makes $r_U(w)=0$. Thus $\sum_{w<4^m}r_U(w)^p=C_p^m$.

For $n<4^m$, at most $m$ shifts $e\in E$ can occur. The mixed counts for the two orders are at most $m$ apiece, by $U\oplus2U=\mathbb N_0$. The count $r_Y(n)$ is a sum over at most $m^2$ ordered shift pairs. At a fixed pair $e,f$ the summand equals $r_U((n-e-f)/2)$ when $n-e-f$ is nonnegative and even, and vanishes otherwise. On this interval its $\ell^p$ norm is at most $C_p^{m/p}$. The triangle inequality for the pointwise majorant of $r_S$ now gives
\[
 \|r_S\|_{\ell^p([0,4^m))}
 \le (1+m^2)C_p^{m/p}+2m\,4^{m/p}.
\]
Since $C_p\ge4$, this has the asserted order as an upper bound.

For the reverse bound let $d=m-1$ and take every $d$-digit word $z$ using $0,1,2$, with leading zeros allowed. Then $n=2z<4^m$. Denote the numbers of ones and twos in $z$ by $\ell$ and $h$. For any two distinct positions $i,j$ containing twos, subtract $2\cdot4^i+2\cdot4^j$ to obtain $w$. Its $\ell$ ones are unchanged. Each of its $2^\ell$ ordered decompositions $w=u+v$ in $U+U$ gives
\[
 2z=(2u+4^{i+1})+(2v+4^{j+1}).
\]
All these pairs, including those obtained by other ordered position choices, are distinct because $2U+E$ has unique decompositions. Consequently $r_S(2z)\ge h(h-1)2^\ell$. Give each word probability $2^{p\ell}/C_p^d$. Its digits are independent, with probability $1/C_p$ of a two. Hence $\mathbb E[h(h-1)]=d(d-1)/C_p^2$. Jensen’s inequality gives
\[
 \sum_{n<4^m} r_S(n)^p
 \ge C_p^d\,\mathbb E[(h(h-1))^p]
 \ge C_p^d\bigl(d(d-1)/C_p^2\bigr)^p.
\]
This matches the upper bound for fixed $p$. Monotonicity between consecutive powers of four gives the formula for arbitrary $N$. In the squared-error formula, subtracting $b$ alters the prefix $\ell^2$ norm by at most $O(\sqrt N\log N)$, which is negligible compared with $N^{(\log_4 6)/2}(\log N)^2$.

## Exact counts at the all-ones words

Put $n_m=(4^m-1)/3$. For $m\ge3$,
\[
 r_S(n_m)=2^m+2m-2.
\]
The ordered $U+U$ count at this word is $2^m$. The intersection $U\cap Y=E$ consists of the powers of four. Of the $U+U$ pairs, exactly $2m$ have a coordinate in $E$: subtracting a single power leaves $m-1\ge2$ ones, so no pair has both coordinates in $E$. This leaves $2^m-2m$ pairs entirely in $U\setminus Y$. The mixed pairs in the two orientations total $2m$, and those orientations have no overlap at this row.

It remains to count the pairs entirely in $Y\setminus U$. Since $n_m$ is odd, the two shifts must be $1$ and $4^j$ for some $1\le j<m$. For each $j$, the half-difference $(n_m-1-4^j)/2$ has exactly $m-2$ digits equal to two; all other digits are zero. It therefore has a unique ordered representation $u+v$ with $u,v\in U$, and $u=v>0$. Both shifted summands are outside $U$, by uniqueness of the $U\oplus2U$ decomposition. Each $j$ contributes exactly two orientations, establishing the formula. Directly $r_S(n_1)=2$ and $r_S(n_2)=4$.
