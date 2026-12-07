# Density of insertions that require many deletions

Let $S$ be an infinite Sidon set of natural numbers. Write $G$ for its positive differences and $\underline d$ for lower asymptotic density. For an integer $K\ge0$, let $H_K$ consist of the missing points $x$ for which deleting at most $K$ old marks never makes $S\cup\{x\}$ Sidon. Then

$$
\underline d(H_K)\;\ge\;\underline d(G).
$$

For a missing $x$, an old mark $b$ is a partner if $x+a=b+c$ for some old marks $a,c$. Each sorted collision row has at most two partners. An old mark occurs as the singleton $a$ in at most one row, by uniqueness of old pair sums. It occurs as a summand in at most one row, by uniqueness of the nonzero old difference $b-x$. Consequently a repair deleting $K$ old marks limits the total number of partners to $4K$.

Choose any $M>0$ marks of $S$ as a set $B$, and let $L=\max B$. For $N\ge L$, count all $(b,d)$ with $b\in B$ and $d\in G\cap[1,N-L]$ according to $x=b+d$. If $d=v-u$ for old marks $u,v$, then $x+u=b+v$. Each missing $x$ admitting a repair with at most $K$ deletions receives at most $4K$ pairs. At every other $x$ there are at most $M$ pairs, since $x$ and $b$ determine $d$. Thus

$$
M\,|G\cap[1,N-L]|\le
4K(N+1)+M\bigl(|H_K\cap[0,N]|+|S\cap[0,N]|\bigr).
$$

Writing $n=|S\cap[0,N]|$, the $n(n-1)/2$ positive differences among these marks are distinct and at most $N$. Hence $n/(N+1)\to0$. The fixed endpoint shift $L$ changes the difference count by at most $L$. Dividing the inequality by $M(N+1)$ and taking lower limits gives $\underline d(H_K)\ge\underline d(G)-4K/M$. The infinitude of $S$ allows arbitrarily large $M$.

In particular, if the counting function of $S$ satisfies $S(x)\ge c\sqrt{x/\log x}$ eventually, the difference-density estimate yields $\underline d(H_K)\ge c^2/(16\log4)$ for every fixed $K$. The finite counting theorem is in [SidonRepairDensity.lean](SidonRepairDensity.lean). The critical-density implication uses [the difference-density estimate](../DifferenceDensity.md).
