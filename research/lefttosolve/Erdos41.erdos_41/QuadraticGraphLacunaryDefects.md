# Lacunary vertical differences in the physical power graph

Let $h,d\ge2$ be integers and $D\ge1$. Let $A=\{a_1<\cdots<a_n\}\subset\mathbb N$ be a $B_h$ row with $a_1=0$ and $a_j\le Dj^h$ at every rank. Write
$$G=\{(a,a^d):a\in A\},\qquad H=G\cup\{(1,0)\}.$$
Constants below depend only on $h,d,D$, unless an additional parameter is indicated. All sumsets allow repetitions, and zero is available for padding.

There are constants $b,c>0$ such that $2bH-2bH$ contains at least $c\log n$ vertical vectors $(0,e_i)$ with $0<4e_i<e_{i+1}$ for consecutive indices, once $n$ is sufficiently large. The auxiliary point $(1,0)$ is independent of the row. It can be eliminated at the cost of a bounded physical shift in each signed record.

* For every fixed $s\ge1$, some fixed $k=k(h,d,D,s)$ satisfies $|kG|\gg_{h,d,D,s}n^h(\log n)^s$. In particular, at $h=3,d=2$, the physical parabola above a prefix-wise cubically capped $B_3$ row has fixed iterated sumsets larger than the ordinary physical cubic volume by any prescribed logarithmic power.
* If a generalized arithmetic progression in $\mathbb Z^2$ with $R$ generators and at most $Kn^h$ slots contains $G$, then $R\gg_{h,d,D,K}\log n/\log\log n$. Properness is unnecessary. For $d=2$ this applies to rows with arbitrary $a_1\ge0$ satisfying the prefix cap, since translating by $a_1$ transforms the parabola by an invertible integral affine map. For $d>2$ the statement concerns the zero-anchored power graph.

## A bounded additive basis inside each prefix

Fix $m\le n$ and $T=a_m\ge1$. Write $A_m=\{a_1,\ldots,a_m\}$. The physical set $B=hA_m\cup\{1\}$ contains 0 and satisfies
$$|B\cap[1,x]|\ge\delta x\quad(1\le x\le T),\qquad
\delta=(2^{h+1}hD h!)^{-1}.$$
For $x\ge1/\delta$ take $j=\lfloor(x/(hD))^{1/h}\rfloor\le m$. Then $j\ge\frac12(x/(hD))^{1/h}$, and the $\binom{j+h-1}{h}\ge j^h/h!$ distinct sums from the first $j$ sites lie in $[0,x]$. Discarding zero gives the bound. For $1\le x<1/\delta$, use 1.

If $C\ni0$ has lower prefix density $\alpha$ through $T$, then $C+B$ has lower prefix density at least $\alpha+(1-\alpha)\delta$. Between successive elements of $C\cap[0,x]$ and after the last, each gap of $g$ unoccupied integers contains at least $\delta g$ occupied elements of the translate of $B$ from its preceding element. Adding over the disjoint gaps proves the assertion. Choose $q=q(h,D)$ with $(1-\delta)^q<1/2$. Every prefix of $qB$ has density greater than $1/2$ on the positive integers through $T$. For each $x\le T$, the sets $qB\cap[0,x]$ and $x-(qB\cap[0,x])$ must intersect. Hence $[0,T]\subset 2qB$. Every $t\in[0,T]$ is thus the first coordinate of a point of $bH_m$, where $b=2qh$ and $H_m=\{(a,a^d):a\in A_m\}\cup\{(1,0)\}$.

## A defect at its natural height

Choose one lift $(t,F(t))$ for every $0\le t\le T$, using $F(a)=a^d$ at actual sites and $F(0)=0$. Nonnegativity gives $0\le F(t)\le t^d$, since each summand has second coordinate at most the $d$-th power of its first coordinate. Put
$$E=\max_{x+y\le T}\left|F(x)+F(y)-F(x+y)\right|.$$
Then for every $t\in[0,T]$,
$$\left|F(t)-tF(T)/T\right|\le2E.$$
Indeed reduce $t=0,\ldots,T-1$ modulo $T$ after subtracting the linear term. Nonwrapping additions have defect at most $E$. For $x+y\ge T$, write $v=x+y-T$ and compare $F(x)$ with $F(T-y)+F(v)$, and $F(T)$ with $F(T-y)+F(y)$. The total error is at most $2E$. Averaging the resulting defect over a complete set of residues $y$ cancels the two translated copies of the function. The stated estimate follows.

For large $j$, the $B_h$ count $\binom{j+h-1}{h}\le h a_j+1$ yields $a_j\ge c_0 j^h$, with $c_0=1/(2h h!)$. Set $\theta=(c_0/(4D))^{1/h}$. At $u=a_{\lfloor\theta m\rfloor}$, for large $m$, we have $\eta T\le u\le T/4$ with $\eta=c_0(\theta/2)^h/D>0$. The preceding inequality at $u$ implies
$$2E\ge u(T^{d-1}-u^{d-1})\ge\eta(1-4^{1-d})T^d.$$
Every defect is at most $T^d$ because both $F(x)+F(y)$ and $F(x+y)$ lie in $[0,(x+y)^d]$. The maximum is attained. Taking its positive orientation gives
$$(0,e_m)\in 2bH_m-2bH_m,\qquad
c_1m^{hd}\le e_m\le D^d m^{hd}$$
for a constant $c_1>0$. Select integer ranks $m_i=m_0Q^i\le n$ with $c_1Q^{hd}>4D^d$. Their positive heights grow by a factor greater than four. All subset sums of the resulting $L\gg\log n$ heights are distinct.

## Growth of the original iterated sumsets

Fix $r\le L$. The $\binom{L}{r}$ vertical sums of exactly $r$ defects lie in $2brH-2brH$. Add one member of $hG$ to each vertical value. The resulting product map is injective. Equality of first coordinates recovers the entire $h$-multiset by $B_h$, hence its graph sum, then the vertical value. Thus
$$|(2br+h)H-2brH|\ge \binom{L}{r}\binom{n+h-1}{h}.$$
Ruzsa's triangle inequality with intermediate set $-hH$ gives
$$|(2br+h)H-2brH|\le\frac{|(2br+2h)H|\,|(2br+h)H|}{|hH|}.$$
Since $0\in H$, $|hH|\ge\binom{n+h-1}{h}$ and $|kH|\le(k+1)|kG|$. This yields $|kG|\ge \binom{n+h-1}{h}\sqrt{\binom{L}{r}}/(k+1)$ with $k=2br+2h$. Taking $r=2s$ proves the logarithmic power bound. Taking $r=\lfloor L/2\rfloor$ also gives polynomial growth beyond $n^h$ at a dilation $k=O(\log n)$.

## Progression rank

Suppose $G\subset P=x_0+\sum_{j=1}^R[0,L_j-1]v_j$ with $\prod L_j\le K n^h$. For $U,V\ge0$, all of $UH-VH$ is contained in
$$(UP-VP)+[-V,U](1,0).$$
Indeed replace every auxiliary point by the zero already in $G\subset P$. The right side has at most $(U+V+1)^{R+1}\prod_jL_j$ elements. Use $U=2br+h,V=2br,r=\lfloor L/2\rfloor$ in the previous product injection. It follows that
$$\binom{L}{\lfloor L/2\rfloor}\le h!K(4br+h+1)^{R+1}.$$
The left side is at least $2^L/(L+1)$. Taking logarithms finishes the rank estimate.

The hypothesis concerns all prefix ranks, as needed for the uniform bounded additive basis. A separate Vandermonde-index estimate in [SharpPhysicalMomentLatticeIndex.md](SharpPhysicalMomentLatticeIndex.md) uses the diameter of a single $B_h$ block and controls ordinary rank-$d$ progressions for the full moment graph.
