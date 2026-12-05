# An explicit modulus for simultaneous induced removal

This calculation makes the choices of constants in the 32-module candidate at `430402188b3511710846278b3bade4515f9d8eb2` explicit. It checks the parameter arithmetic in the proof of `OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1.H2`. The check uses the combinatorial estimates in `W390Packing`, `W390Landmark`, `W390AnchorBlocks` and the representative-sampling lemmas in that candidate. The full candidate has its own Lean verification record.

## The witnesses

Given an edit tolerance $\eta>0$, choose any integer $a\ge0$ with $\eta'=2^{-a}\le\eta$. Put $u=a+5$ and $\varepsilon=2^{-u}=\eta'/32$. All the following displayed integers are positive.

\[
\begin{aligned}
G&=2^{u+8}, & k&=(u+7)G, & l&=32\cdot2^u+1,\\
A&=3k+l, & B&=32\cdot2^u(A+1), &q&=2^{20}B^2,\\
m&=q^{253}, &H&=m+q+1, &K&=((m+1)2^m)^{k+l}2^{kl},\\
D&=(72\cdot2^a+1)K+24\cdot2^a+2,
&N&=\max\{2D,G+1,B+1,6\}.
\end{aligned}
\]

Here $G$ is an integer parameter. Write $\mathcal G$ for the input hypergraph. An explicit positive rational threshold for the one-edge four-set density is
\[
\delta=\frac1{\max\{16(k+l+1)B^mH^4,\ 8192\cdot2^u(k+1),\ 8(2D)^4\}}.
\]

## Separating rows and selecting landmarks

For any integer $T\ge2$, Bernoulli's inequality gives
$(1+1/(T-1))^T\ge1+T/(T-1)>2$. Taking reciprocals yields $(1-1/T)^T<1/2$. Thus $(1-1/G)^k<2^{-u-7}$. For the independent column samples, $B\le2^B$ implies $q^{506}\le2^{506(20+2B)}$. Also
\[
q/B=2^{20}B>506(20+2B)+1
\]
for every $B\ge1$. The Bernoulli estimate with $T=B$ gives $m^2(1-1/B)^q<1/2$. For the strict Sauer threshold,
$\sum_{i<252}{q\choose i}\le252q^{251}<q^{253}=m$, since $q>252$.

Set $\rho=1/B$ and $\tau=1/[8(k+l+1)]$. The first denominator in $\delta$ gives
$\delta\le\tau\rho^m/(2H^4)$. The pivot-count estimate therefore bounds the exceptional pivot set by $\tau n$ and supplies fewer than $m$ centers outside it. For $n\ge N$ take $r=\lceil n/G\rceil$ and $d=\lceil n/B\rceil$. Both lie in $[1,n]$, with $1/G\le r/n<2/G$ and $1/B\le d/n<2/B$.

The four terms in the ordered landmark estimate satisfy
\[
256k\delta\le\varepsilon/32,\qquad
4r/n<\varepsilon/32,\qquad
1/(l+1)<\varepsilon/32,\qquad
2(1-r/n)^k<\varepsilon/64.
\]
Their sum is less than $7\varepsilon/64<\varepsilon/4$. The cost of replacing the observed link rows by their centers satisfies $2Ad/n<4A/B<\varepsilon/8$. Also $2(k+l)\tau<1/4$, so the exceptional-set restriction permits the joint landmark choice. The bounded approximation estimate gives an ordered error at most $\varepsilon n^3$ with $K$ labels. The value of $K$ follows directly from the Lean types. Each row label is an optional center and a Boolean profile on $m$ indices. Each vertex has $k+l$ row labels and $kl$ additional Boolean entries.

## From ordered error to a clean repair

For $n\ge N$ put $s=\lfloor n/D\rfloor$. Then $s\ge2$, $Ks<Ds\le n$, and $n<D(s+1)\le2Ds$. The balanced refinement has at most $Ks$ exceptional vertices and block sizes between $s$ and $(K+1)s$. Its real-valued table error $R$ satisfies
$R\le\varepsilon n^3+3Ksn^2$. Since $D=8\cdot2^a(9K+3)+K+2$,
\[
2R+3n^2(K+1)s\le2\varepsilon n^3+(9K+3)sn^2
<3\eta'n^3/16.
\]

Let $b$ count the four-subsets inducing exactly one edge in the tetrahedron-free input $\mathcal G$. From $b\le\delta{n\choose4}$ and the third denominator,
$b\le n^4/[8(2D)^4]\le s^4/8$. The representative-sampling estimate gives failed fraction at most $b/s^4\le1/8$. The unconditional mean edit cost is bounded by $(2R+3n^2(K+1)s)/6<\eta'n^3/32$. Consequently at least one clean sample costs less than $\eta'n^3/28$. Its pullback is tetrahedron-free and has no four-set with exactly one edge. For $n\ge6$ one has $n^3/12\le{n\choose3}$, by $n^2-6n+4\ge0$. The number of added and deleted triples is therefore at most $\eta{n\choose3}$.

At the endpoint $n=2D$, the hypothesis itself forces $b=0$, since $b\le1/8$. For a concrete arithmetic check, $a=1$ gives $G=16384$, $k=212992$, $l=2049$, $B=1312821248$, and $q=1807220347188310184034304$. These expressions also specify $m,K,N,\delta$ exactly without expanding the resulting large integers.

## A restriction on every valid modulus

On vertices $0,\ldots,5$, write $ijk$ for the triple $\{i,j,k\}$. Let the edge set be
\[
012,\ 013,\ 024,\ 124,\ 034,\ 134,\ 234,\ 015,\ 125,\ 135,\ 235,\ 045 .
\]
The 15 four-sets include no tetrahedron and a single one-edge set, $0235$. Removing $235$ leaves $2345$ with one edge. Adding $023,025,035$ respectively completes a tetrahedron on $0234,0125,0135$. Each of those four obstructions contains exactly one triple internal to $0235$. Consequently any clean repair edits at least one internal and one external triple. Deleting $234$ and $235$ is a clean repair. The exhaustive six-vertex distance check examines all 15 quartets and records the four obstructions and the minimum edit cost.

Replace each vertex $i$ by $s_i\ge1$ clones and take all crossing triples over the base edges. A quartet with exactly three distinct labels has zero or two edges. Quartets with fewer distinct labels have zero. A quartet with four distinct labels has the same edge pattern as its base quartet. The clone construction preserves tetrahedron-freeness, and it preserves cleanliness when applied to a clean graph.

For *arbitrary* clean repairs of the enlarged graph, choose one clone independently and uniformly from each class. Each transversal is clean. Give a base triple $ijk$ weight $s_i s_j s_k$. Its expected contribution to the weighted transversal edit cost is precisely the number of edited crossing triples over $ijk$. This bounds the full edit cost from below by the minimum weighted base repair. Cloning a minimum-weight clean base repair attains equality.

Now let $s_0=s_2=s_3=s_5=q$ and $s_1=s_4=M\ge q$. The required internal edit costs $q^3$, the external edit costs at least $q^2M$, and the two deletions attain their sum. Exactly $q^4$ quartets have one edge. With $r=q/M$, scaling all classes by a common integer gives limiting normalized fractions
\[
E(r)=\frac{6r^2(1+r)}{(2+4r)^3}
\quad\text{for the minimum edit cost,}\qquad
B(r)=\frac{24r^4}{(2+4r)^4}
\quad\text{for one-edge quartets.}
\]
At $r=1$ the fractions are $1/18$ and $1/54$. For any valid removal threshold $\delta(\eta)$ and any rational $r\in(0,1]$ with $E(r)>\eta$, one must have $\delta(\eta)\le B(r)$. Otherwise arbitrarily large common multiples satisfy the bad-quartet hypothesis but violate the edit bound. The function $E$ is continuous and strictly increasing near zero. Approaching the solution $E(r)=\eta$ from above and then letting $\eta$ decrease to zero gives
\[
\limsup_{\eta\downarrow0}\frac{\delta(\eta)}{\eta^2}
\ \le\ \lim_{r\downarrow0}\frac{B(r)}{E(r)^2}
=\lim_{r\downarrow0}\frac{2(2+4r)^2}{3(1+r)^2}
=\frac83 .
\]
This upper bound uses only the six-vertex obstruction and transversal averaging.

## A nine-vertex obstruction gives a quartic upper bound

Let the four light vertices be $0,1,2,3$ and the five heavy vertices be $4,5,6,7,8$. On these labels take the following 45 triples.

```
012 014 015 017 018 024 025 027 028 034 035 036 047 048 057
058 067 068 126 134 136 137 138 146 156 167 178 234 236 237
238 246 256 267 268 278 345 348 356 357 358 468 478 568 578
```

Of the 126 quartets, 15 have zero edges, one has one edge, 61 have two edges and 49 have three edges. The unique exception is $0123$. Every clean repair must change a triple containing at least two heavy labels. The finite argument fixes the values of all 50 triples containing two or three heavy labels. For each pair of light vertices, list the possible subsets of heavy vertices completing the pair to an edge, subject to cleanliness on every quartet formed by this pair and two heavy labels.

| Light pair | Possible heavy subsets |
|---|---|
| 01 | 458, 4578, 4568 |
| 02 | 458, 457, 4578 |
| 03 | 46, 456 |
| 12 | 6 |
| 13 | 4678, 457 |
| 23 | 478, 4678, 4578 |

There are $3\cdot3\cdot2\cdot1\cdot2\cdot3=108$ assignments. Checking the quartets with three light vertices eliminates 107 of them. For the surviving assignment the four light triples $012,013,023,123$ are forced to have indicators $1,0,0,0$, respectively. Thus the fixed boundary has no clean extension. The accompanying `verification/anchored_obstruction.py` also tests all $108\cdot16$ assignments to the remaining four bits directly. It records the same unique completion outside $0123$.

Give each light label $q$ clones and each heavy label $M\ge q\ge1$ clones. The resulting graph is tetrahedron-free and has exactly $q^4$ one-edge quartets. In any clean repair, each transversal changes at least one boundary triple. Each such triple has weight at least $qM^2$. Averaging the weighted edits over transversals proves that at least $qM^2$ edits are necessary, including for repairs that change triples with repeated labels.

In fact the minimum number of edits is exactly $qM^2+q^2M+q^3$ for all $1\le q\le M$. Each clean base repair changes an inner triple to repair $0123$. Changing $012,013,023,123$ forces a change to another triple on $0126,0134,0234,1235$, respectively. Each listed quartet has only one all-light triple, so this forces an additional edit with precisely one heavy label. The boundary argument supplies a third edit with at least two heavy labels. Their weights add. Deleting $012$ and $126$ and adding $168$ gives a clean base graph, as checked on all 126 quartets. Its blowup attains the three charges simultaneously.

Set $r=q/M$. Multiplying all class sizes by a common positive integer gives a limiting bad-quartet fraction $B(r)=24r^4/(5+4r)^4$ and a lower bound $E(r)=6r/(5+4r)^3$ on the limiting edit fraction. For fixed $\eta>0$ and rational $r$ satisfying $E(r)>\eta$, if $\delta(\eta)>B(r)$, sufficiently large multiples would satisfy the registered bad-quartet hypothesis and violate its edit conclusion. Thus $\delta(\eta)\le B(r)$. For $0<r<5/8$ the derivative $E'(r)=6(5-8r)/(5+4r)^4$ is positive. For every sufficiently small $\eta$, approach the unique solution of $E(r)=\eta$ on this interval by rationals from above. Continuity gives

\[
\limsup_{\eta\downarrow0}\frac{\delta(\eta)}{\eta^4}
\le \lim_{r\downarrow0}\frac{B(r)}{E(r)^4}
=\lim_{r\downarrow0}\frac{(5+4r)^8}{54}=\frac{390625}{54}.
\]

This is a necessary bound for every valid choice of the registered removal threshold. The finite certificate and the asymptotic derivation are separate from the kernel check of the existence theorem.

An integer choice gives the same coefficient directly, without differentiating. For small $\eta>0$ put $A=6/(125\eta)$ and $m=\lceil A\rceil-5$, so $m+4<A\le m+5$. For $m\ge2$, $(5m+4)^3\le125(m+4)m^2$. Taking $(q,M)=(1,m)$ therefore gives an edit fraction greater than $\eta$ and forces $\delta(\eta)\le24/(5m+4)^4$. Since $\eta\ge6/[125(m+5)]$, for $m\ge5$ one has

\[
\frac{\delta(\eta)}{\eta^4}\le \frac{390625}{54}\left(1+\frac5m\right)^4\le\frac{390625}{54}\left(1+\frac{75}{m}\right).
\]

The final inequality follows by expanding and using $0\le5/m\le1$. As $\eta$ decreases to zero, $m$ exceeds every fixed integer. The research theorem `W390ObstructionScale.quartic_threshold` states the resulting uniform bound with an explicit positive radius for each slack $\varepsilon>0$.
