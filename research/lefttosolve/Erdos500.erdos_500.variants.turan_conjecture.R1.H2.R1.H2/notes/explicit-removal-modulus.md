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
