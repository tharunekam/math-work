# A parameter-only extension for finite dyadic difference packings

Suppose each positive difference formed inside one of the completed rows has a unique ordered representation across those rows. Let there be P marks and F such differences. A fresh row with 2^j sites admits a rotation with the following simultaneous guarantees. For any prime q with v=q(q−1)≤2^j, it contributes precisely

    s = ceil((q−1)²/(q−1+2F))

marks, creates s(s−1)/2 new internal differences, and places at least ceil(st/v) marks among its first t sites for every 0≤t≤v. Only the cardinalities P,F enter the bound. At t≥v all s marks have been counted.

Use the cyclic CRT ruler of q−1 labels modulo v described in PhaseLift.md. Build a graph on its labels. For each old positive difference d, join labels separated by d modulo v when such a pair exists. If d is zero modulo v there is no pair of distinct labels. Otherwise there is at most one unordered edge for this d by directed difference uniqueness, including when both signs coincide. Thus the graph has at most F edges.

In a random order of the vertices, keep each vertex that precedes every neighbor. This gives an independent set, and a vertex of degree e survives with probability 1/(1+e). Cauchy–Schwarz gives an expected size of at least (q−1)²/(q−1+2F). Choose a successful order, thin the independent set to exactly s labels, and rotate its characteristic sequence to start immediately after a minimum of its centered partial sums. Every initial segment now contains at least its proportional share of the marks. Rotation preserves difference residues. Within the fresh row its positive distances are unique, and none equals an old distance. This proves the extension step and its stated update of F. All choices could be made by finite search.

Starting with the single mark 1 in row 0, the recurrence gives the registered R1.H1 counting and packing conditions with **d=2, K=2 for every horizon N≤6,410,649,269,476**. The certificate uses no stored mark lists or greedy search. RowExtension.py chooses the largest admissible prime at every row, starting with q=2 in row 1, and prints every parameter. For an inclusive cutoff x in row j, let r be the certified number of new marks so far. For r<s, the last possible x at this count is 2^j+floor(rv/s)−1. For r=s it is 2^(j+1)−1. The script checks the largest x of each such interval against ((P+r)(j+1))², recording the first failed lower estimate. Restriction to smaller horizons preserves the required differences and every earlier count.

These estimates construct finite witnesses using only the within-row uniqueness required by R1. The first failure is a limitation of this recurrence and prefix guarantee. The nonuniform epoch construction in RulerEpoch.md supplies a longer concrete witness. Both methods leave unbounded horizons at fixed d,K open.

## Sparse rows and the cost of separating difference ranges

Write $I_i=[2^i,2^{i+1})\cap\mathbb N$ and $A(x)=|A\cap[1,x]|$. A family of rows $B_i\subseteq I_i$ is *packed* if each positive integer occurs as $v-u$ for at most one triple $(i,u,v)$ with $u,v\in B_i$ and $u<v$. Write $P_j=\sum_{i<j}|B_i|$. Every packed family satisfies $P_j\le C_0 2^{j/2}$ for an absolute constant $C_0$. Indeed, $\binom{|B_i|}{2}<2^i$, so $|B_i|\le 1+2^{(i+1)/2}$, and the dyadic sum is geometric.

### Sparse-row equivalence

The following existence statements are equivalent. The logarithmic exponent in the prefix bound may change when passing from one formulation to the other.

1. There exist fixed integers $d\ge0$ and $K\ge1$ such that every $N$ admits a packed set $A\subseteq[1,N]$ with $k\le A(k)^2(1+\lfloor\log_2 k\rfloor)^d$ for $K\le k\le N$.
2. There exist constants $c,G>0$, $C\ge0$ and an integer $j_0\ge2$ such that for arbitrarily large integers $n$ one can choose packed rows at selected indices $1\le i<n$. For every integer $j_0\le j\le n$, some selected index satisfies
   $$j-\lceil G\log_2 j\rceil\le i<j,\qquad |B_i|\ge c\,2^{i/2}/i^C.$$

The strict upper endpoint $i<j$ ensures a complete row is already available at the start of $I_j$. The range from $j_0$ through $n$ controls both ends of each finite family. Families for different $n$ may be unrelated.

**From 1 to 2.** Fix $G>d$ and use a witness through $2^{n+1}-1$. At $k=2^j-1$, statement 1 gives $P_j\ge 2^{(j-1)/2}j^{-d/2}$ for sufficiently large $j$. Set $w=\lceil G\log_2 j\rceil$. The general upper bound gives $P_{j-w}\le C_0 2^{j/2}j^{-G/2}\le P_j/2$, uniformly for sufficiently large $j$. Put $f_i=|B_i|2^{-i/2}$. Then $2^{-j/2}(P_j-P_{j-w})$ is the sum of $2^{-(j-i)/2}f_i$ over $j-w\le i<j$. Its weights sum to at most $\sum_{r\ge1}2^{-r/2}=1+\sqrt 2$. Some such row therefore has $f_i\ge c_1 j^{-d/2}\ge c_2 i^{-d/2}$, since $i\ge j/2$ eventually. Retain the rows meeting this last bound. Their indices satisfy statement 2 with a common $j_0$.

**From 2 to 1.** For $k\in I_j$ with $j_0\le j\le n$, its selected predecessor gives
$$A(k)\ge c\,2^{i/2}/i^C\ge (c/2)\sqrt{k}\,j^{-(C+G/2)}.$$
Choose any integer $d>2C+G$ and increase the fixed $K$ so that the surplus power absorbs $c/2$. This yields statement 1 through $2^{n+1}-1$. Restriction of a sufficiently long witness proves it at each prescribed $N$.

### A one-cut obstruction for nearly disjoint difference ranges

Let $B=2^J$ with $J\ge1$ and let $D\ge1$ be an integer. Suppose every within-row distance of the rows before $B$ is at most $D$. Fix $0<\varepsilon\le1$, set $t=\min(3/2,1+\varepsilon)$ and $y=\max(B-1,\lfloor D^t\rfloor)$. Suppose the rows starting at or after $B$, restricted to marks at most $y$, use at most $D^{1-\varepsilon}$ distinct distances in $[1,D]$. Then
$$A(y)\ll_\varepsilon y^{1/(2t)}\sqrt{\log(2+y)}.$$
The estimate is uniform in $J,D$. At infinitely many cuts with $J\to\infty$, it gives a subsequence with growth exponent at most $\max(1/3,1/(2+2\varepsilon))$. This rules out the bound in statement 1 for an infinite packed set with such cuts, and rules out any fixed $d,K$ for a sequence of finite families exhibiting these cuts when each family reaches its associated $y$. The hypothesis on the later rows holds automatically if the earlier rows leave at most $D^{1-\varepsilon}$ unused distances in $[1,D]$.

**Proof.** Let $M=P_J$. The total number of old pairs is at most $D$. By Cauchy–Schwarz, $M^2\le J\sum_{i<J}|B_i|^2\le J(M+2D)$, hence $M\le J+\sqrt{2JD}$.

If $B>D^t$, then $y=B-1$, $J=\log_2(y+1)$ and $D<(y+1)^{1/t}$. Substitution in the bound for $M$ proves the result since $\log(2+y)\ll y^{1/(2t)}\sqrt{\log(2+y)}$. This includes bounded $D$ and arbitrarily large $J$.

If $B\le D^t$, then $y=\lfloor D^t\rfloor\ge B$ and $D\ge2$. Divide the portion of each later row up to $y$ into consecutive cells of at most $D$ sites. Their number $H$ satisfies $H\le y/D+1+\log_2 y\ll_\varepsilon D^{t-1}$, since $t>1$. If these cells contain $N$ marks in total, their internal pairs have distinct distances less than $D$, so Cauchy–Schwarz gives $N^2\le H(N+2D^{1-\varepsilon})$. Thus $N\le H+\sqrt{2HD^{1-\varepsilon}}\ll_\varepsilon\sqrt D$, using $t-1\le1/2$ and $t-\varepsilon\le1$. Combine this with the bound for $M$, $J\le\log_2 y$, and $D^t<y+1$.

**Complete separation.** If every later positive within-row distance exceeds $D$, one can improve the logarithmic factor at a possibly different cutoff. There is $z\ge B-1$ with $A(z)\ll(z\log(2+z))^{1/3}$, provided the family extends through $z=\max(B-1,DM)$ when $M\ge2J$. For $M<2J$ take $z=B-1$. Otherwise $M^2\le8JD$ by the old-pair estimate. If $DM<B$, take $z=B-1$ and use $M^3\le8JDM<8JB$. If $DM\ge B$, take $z=DM$. Spacing greater than $D$ gives at most $z/D+1+\log_2 z$ later marks through $z$. Now $z/D=M$ and $M^3\le8Jz$, proving the claim.
