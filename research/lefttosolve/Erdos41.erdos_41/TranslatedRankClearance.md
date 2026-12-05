# Translated clearance of actual sums and constant rank boxes

Let $A$ be a $B_3$ subset of the nonnegative integers. Write $N_A(x)=|A\cap[0,x]|$ with value zero for $x<0$. Repetition of a vertex is allowed in a sum. If an interval of real length $2H$ contains $s$ vertices of $A$, their unordered triples give $\binom{s+2}3\le \lfloor6H\rfloor+1$. Thus the number of vertices of $A$ in any such interval is at most $C(1+H)^{1/3}$ with an absolute constant.

## A translated incidence count

Take any two $r$-element subsets $U,V\subseteq A$, any real $b$, and $H\ge0$. Count triples $(u,v,z)\in U\times V\times A$ satisfying
$$|b+u+v-z|\le H.$$
There are at most
$$2(\lfloor2H\rfloor+1)+r\,|U\cap[-b-H,-b+H]|+r\,|V\cap[-b-H,-b+H]|.$$
Indeed a signed integer $u+v-z$ with $z\notin\{u,v\}$ determines the entire unordered positive pair and the negative entry. Equating two records gives the triple-multiset equality $\{u,v,z'\}=\{u',v',z\}$, forcing $z=z'$ and then the positive pairs equal. There are at most two orientations and at most $\lfloor2H\rfloor+1$ available signed integers. If $z=u$ the surviving entry is $v$, and if $z=v$ it is $u$, giving exactly the two displayed error upper bounds. Repeated positive entries cause no problem. This bound also applies to the number of pairs whose translated sum lies within $H$ of $A$. The inequalities survive after conditioning on any additional summands, since $b$ is arbitrary. For $d\ge2$, any $d$ independent uniform choices from $r$-element subsets of $A$ therefore satisfy
$$\sup_b\Pr\{\operatorname{dist}(b+X_1+\cdots+X_d,A)\le H\}
\le C\left((H+1)/r^2+(H+1)^{1/3}/r\right).$$

The endpoint of the corresponding untruncated reciprocal estimate is sharp for arbitrary translations. Put $D=\operatorname{dist}(b+\sum X_j,A)$ and $Z=r^2/(1+D)$. For $1\le u\le r^2$ the preceding bound at $H=r^2/u$ gives $\Pr(Z\ge u)\le C(u^{-1}+r^{-1/3}u^{-1/3})$. Integrating with weight $u^{-1/2}$ up to $r^2$ proves $\sup_{b,r}\mathbb E\sqrt Z<\infty$. Every exponent $p>1/2$ fails for the translation-uniform class already for $d=2$: choose a particular $v_0\in V$ and $b=-v_0$. For every $u\in U$, $(u,v_0)$ gives $D=0$; hence $\mathbb E Z^p\ge r^{2p-1}$. Arbitrarily large finite $B_3$ sets exist, for instance powers of four.

For nonnegative $b$ and all inputs drawn from ranks at least $r$, the inverse exponent improves to every $p<1$. Cubic packing gives $a_r\gg r^3$ for large $r$. For $H\le r^2$, all further nonnegative summands only increase the center, so neither cancellation type can occur. The proper term alone bounds the tail by $C/u$ for $1\le u\le r^2$.

## Translating the whole rank table

Now assume an infinite $A$ has $a_i\le C i^3$. Fix $d\ge2$ and a positive integer $L$. Take starting indices $\mathbf i$ independently uniformly in $[r,2r)\cap\mathbb Z$. At each start form the entire rank box
$$\{(i_1+j_1,\ldots,i_d+j_d):0\le j_k\le L\}.$$
For any deterministic $W_r=o(r^2)$, on every logarithmic Følner range of $r$, the harmonic mean of the following quantity tends to zero:
$$\sup_{b\in\mathbb R}\Pr_{\mathbf i}\big\{N_A(b+s+\textstyle\sum_k a_{i_k+j_k})\ \text{is nonconstant over all } |s|\le W_r,\ 0\le j_k\le L\big\}.$$
In particular the triples, pairs, or higher sums at all box corners and interior sites lie between the same two consecutive vertices, allowing the bottom unbounded interval.

To see this, fix $\eta>0$. The event that some input span $a_{i+L}-a_i$ exceeds $\eta r^2$ has mean frequency tending to zero by StationaryRankSlopeCollapse.md: for fixed $L$ the witness threshold on $[r,2r)$ is at least a fixed positive multiple of $L i^2$. Otherwise the translated center $b+\sum a_{i_k}$ moves by at most $W_r+d\eta r^2$ everywhere within the box. The incidence bound makes the probability that this center is within that distance of any vertex of $A$ at most $C_d\eta+o(1)$, uniformly over the real center $b$. First average on any diverging logarithmic range, then send $\eta$ to zero. The same proof gives a common margin $\eta r^2$ for a proportion at least $1-C_d\eta-o_{\log}(1)$, interpreting the latter estimate in logarithmic means for every fixed $\eta>0$.

For the exact integer four-site case $d=2,L=1$, the common rank pertains to all four sums $a_i+a_j, a_{i+1}+a_j, a_i+a_{j+1}, a_{i+1}+a_{j+1}$ after the same arbitrary shift. One may restrict $i$ and $j$ to separate comparable rank subintervals of length at least $\delta r$ by division by their choice probabilities. This result permits the exceptional pairs and the common output rank to depend on the shift. It does not give positive lower cubic density or exclude it.
