# Critical counts on windows with a fixed logarithmic scale ratio

Let $s(x)=\sqrt{x/\log x}$ for $x>1$ and let $A(x)$ count the elements of $A$ between $1$ and $\lfloor x\rfloor$.

**Theorem.** For each $c>0$ and $C>3c^2$ there is an infinite Sidon set $A$ of positive integers with $\liminf_{x\to\infty} A(x)/s(x)=0$ and a sequence of integers $N_j\to\infty$ such that, for $Y_j=\lceil C N_j/\log N_j\rceil$,

$$
\lfloor c s(x)\rfloor-1\le A(x)\le \lfloor c s(x)\rfloor
\quad\text{at every integer }Y_j\le x\le N_j.
$$

The window spans a factor asymptotic to $(\log N_j)/C$. The construction verifies the count at every integer in that window. A separate sequence of earlier times has critical ratio tending to zero.

## A ruler that accommodates an existing prefix

Suppose the current finite nonempty Sidon set is $F\subseteq[1,B]$. Choose an odd prime $p>B$, and write $e_i$ for the least nonnegative residue of $i^2$ modulo $p$. Set

$$
P=3p+B,\qquad Q=p+B,\qquad
g_i=P i+Q+e_i\quad(0\le i<p),\qquad N=Pp+Q.
$$

Every subset of these $p$ marks can be adjoined to $F$. The verification covers all unordered pair sums, including diagonal pairs.

- All $g_i$ exceed $2B$, so any sum involving a new mark exceeds every old–old sum.
- Consecutive new marks differ by at least $P-(p-1)>B$. Thus $g_i+f=g_j+f'$ with $f,f'\in F$ implies $i=j$ and $f=f'$.
- A new–new sum cannot equal a mixed sum. For $f\in F$ we have $0<Q+e_i+e_j-e_k-f<P$. The lower bound follows from $Q-(p-1)-B=1$. The upper bound follows from $Q+2(p-1)<P$. An equality $g_i+g_j=g_k+f$ would make that integer a multiple of $P$.
- If $g_i+g_j=g_k+g_l$, then $P(i+j-k-l)=e_k+e_l-e_i-e_j$ has absolute value less than $2p<P$. Hence the index sums are equal, as are the sums of the residues. Modulo $p$ this gives equal sums and equal sums of squares for the two pairs of indices. Since $p$ is odd their products agree, so the two unordered pairs are the roots, with multiplicity, of the same monic quadratic in the field. Index representatives in $[0,p-1]$ give equality over the integers.

The first mark is $Q$. Consecutive gaps are less than $P+p$, and the last gap, from $g_{p-1}$ to the sentinel $N$, equals $P-1$. In addition, for $Q\le a<b\le N$ the interval $(a,b]$ contains at least $(b-a)/P-2$ marks. Indeed it contains every $g_i$ for which $a<Pi+Q\le b-(p-1)$. This interval of indices contains at least $(b-a-(p-1))/P-1$ integers when its length is nonnegative. The bounds on $a,b$ put those indices in $[0,p-1]$. If the length is negative the stated bound is immediate.

## Tracking every count increment

Hold $F,B,c,C$ fixed while increasing $p$. Write $Y=\lceil CN/\log N\rceil$ and $Z=\lfloor\sqrt Y\rfloor$. We have $N/p^2\to3$, $P/p\to3$, $Y/N\to0$, and $\log Y/\log N\to1$. In particular,

$$
\frac{(Y-Z)/P}{c\sqrt{Y/\log Y}}
\longrightarrow \frac{\sqrt{C/3}}{c}>1 .
$$

Start with $F=\{1\}$. At stage $j$, take $p$ large enough that $Z$ exceeds $2B$ and the preceding stage endpoint, and require $|F|/s(Z)\le1/j$. Use the reservoir $(\max\{Q,Z\},Y]$. It loses only $o(Y)$ of the interval, since $Q=O(p)=o(Y)$ and $Z=o(Y)$. Choose exactly $\lfloor c s(Y)\rfloor-|F|$ marks from the reservoir. This number is positive, and the interval bound and strict limiting inequality above give enough marks for large $p$.

For $x\ge Y>e$, $0<(cs)'(x)\le c/(2\sqrt{Y\log Y})$. Successive real crossing times of integers by $c s(x)$ after $Y$ are therefore separated by at least $2\sqrt{Y\log Y}/c$. Relative to the maximum pool gap we have

$$
\frac{2\sqrt{Y\log Y}}{c(P+p)}\longrightarrow\frac{\sqrt{3C}}{2c}>1.
$$

For each integer $k$ strictly larger than $\lfloor c s(Y)\rfloor$ and at most $\lfloor c s(N)\rfloor$, take its crossing time and add the first available pool mark at or after it. Every such time exceeds $Y$, so the pool marks already used in the reservoir are immaterial. A rounding delay is at most $P+p$, and the spacing of crossings prevents any two from using the same mark. A crossing beyond the last pool mark can be omitted, and the terminal gap allows at most one such crossing. At any observation time there is at most one pending or omitted increment. This gives the theorem's two inequalities.

All future stages place their marks above the current $N$. Thus $A(Z)=|F|$ forever at the trough of each completed stage, while every window keeps its prescribed counts. The finite-stage Sidon verification applies to any finite set of endpoints in the union, and the positive number of marks added at each stage makes the union infinite.

The parameters may also be fixed separately at each stage as any prescribed sequence $c_j>0$, $C_j>3c_j^2$. At stage $j$ additionally take $\log N_j>j C_j$ and increase the prime enough to meet that stage's strict inequalities and trough condition. This allows unbounded $c_j$ on windows whose multiplicative lengths tend to infinity. The constant $3$ here is a sufficient construction bound.

## Verification of the digit construction

There is a second way to protect the old prefix. Take an integer $m>B+1$ and, for nonnegative $z$, define $\Phi(z)=8m\lfloor z/m\rfloor+3m+(z\bmod m)$. Old residues modulo $8m$ lie in $[0,m)$, and new residues lie in $[3m,4m)$. Residues of old–old, old–new and new–new sums lie respectively in $[0,2m)$, $[3m,5m)$, and $[6m,8m)$, hence these types cannot collide.

Use the elementary Erdős–Turán ruler $z_i=2pi+e_i$. Its Sidon verification is the same index-sum and quadratic argument above with coefficient $2p$, since the absolute difference of two residue sums is at most $2p-2$. A new–new identity after applying $\Phi$ determines both the sum of the high digits and the sum of the low digits, since $6m+(z_i\bmod m)+(z_j\bmod m)<8m$. It therefore implies the original equality of pair sums. For a mixed identity, consecutive images are at least $p+1>B$ apart, since $\Phi(z)=z+7m\lfloor z/m\rfloor+3m$ is noncontracting. This forces the old and new marks individually to agree.

For $d\ge0$, $\Phi(z+d)-\Phi(z)\le8d+7m$. With $N=\Phi(2p^2)$ the initial pool point is $3m$, consecutive gaps and the last gap to $N$ are at most $24p+7m$, and $N=16p^2+3m-7(2p^2\bmod m)$. For fixed $m$ the maximum-gap bound is $(6+o(1))\sqrt N$. Consequently even a reservoir restricted to $(\lfloor Y/2\rfloor,Y]$ has enough points whenever $\sqrt C>12c$. The crossing separation suffices when $\sqrt C>3c$. For instance $C=256(1+c)^2$ satisfies both strict bounds uniformly independently of the old prefix. This independently verifies the fixed-coefficient window obtained by the digit map.
