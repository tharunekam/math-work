# The unique largest gap between admissible Fibonacci shifts

For $k\ge5$, let
$$
S_k=\{F_s+F_t^2:2\le s,t\le k,\ F_s\text{ or }F_t\text{ odd}\},
$$
with $F_0=0,\ F_1=1$. The unique largest gap between consecutive elements of $S_k$ has endpoints
$$
A=F_{k-1}^2+F_k,\qquad B=F_k^2+1.
$$
Exactly $B-A-1$ integers lie strictly between them. For $k=5$ these are 15 through 25. For $k=73$ the interval contains 402010903091412269100931437360 missing shifts.

The indices $(k,k-1)$ realize $A$ because adjacent Fibonacci numbers cannot both be even. The indices $(2,k)$ realize $B$. For $t<k$ every shift is at most $A$, and for $t=k$ every shift is at least $B$. The shift $T=F_{k-1}^2+1$ is also present.

Put $a=F_{k-2}$, $b=F_{k-1}$, and $c=F_k=a+b$. The recurrence gives $1\le a\le b$, $b\ge2$, and $b+1\le2a$. Consequently $2b^2+c\le c^2$, since
$$
c^2-2b^2-c=a(a-1)+b(2a-b-1)\ge0.
$$
Also $c\le2b\le b^2$. Every other adjacent gap fits between 2 and $T$, between $T$ and $A$, or between $B$ and $c^2+c$. Each interval has length at most $b^2$, whereas $B-A>b^2$.

The universal theorem has a stock Lean kernel receipt. An independent enumeration checks all 124 index boxes from 5 through 128. The isolated-prime translation theorem applies to this finite set for each fixed index bound. The registered conjecture permits arbitrarily large indices.
