# The disjoint-plane graph has diameter at most three

Use the incidence matrices $P,L,G$ and adjacency matrix $A$ from the [integer walk proof](README.md). Every eigenvalue of $A$ outside its constant degree $240$ is in $[-40,64]$. Any two distinct planes meeting in one point have at least 1,776 length-three paths in the disjointness graph. Two sharing a physical line have at least 1,616 such paths and at least twenty common disjoint planes.

## A bound from the point stars within each plane

Let $U$ be the physical-lines-by-points incidence matrix. For each plane $B$, its local $26$-by-$13$ lines-by-points matrix $M_B$ has row sum three and column sum six. The positive semidefinite matrix $M_B M_B^t$ has eigenvalue $18$ on the all-ones vector. On the support of its 26 lines,
$$M_B M_B^t\succeq (18/26)J.$$
Embed each local matrix in the coordinates of all 2,926 physical lines. Its off-diagonal sum over all planes counts a pair of intersecting lines once, since they span a unique plane. Its diagonal is $13\cdot3=39$, while $UU^t$ has diagonal three. The sums of the local all-ones matrices and local point Gram matrices therefore give
$$UU^t+36I\succeq (18/26)L^tL.$$
In particular, $\|Lw\|^2\le52\|w\|^2$ for every line vector $w$ orthogonal to the columns of $U$.

Let $E$ be the span of the columns of $P$. Its dimension is $133$ since $P^tP=130I+13J$. We have $LU=6P$. For $v\in E^\perp$ take $w=L^tv$, which is orthogonal to the columns of $U$. The subspace $E^\perp$ is invariant under $LL^t$ by the incidence equations in the preceding proof. Applying the bound to its eigenvectors gives $0\le LL^t\le52I$ on $E^\perp$. On this space $A=2(LL^t-20I)$, so the spectrum is contained in $[-40,64]$. On $E$ the eigenvalues are the degree $240$ on constants and $-26$ on point contrasts. In particular the graph is connected. The [rooted equality calculation](equality.md) describes the local configurations when a plane attains the upper triangle bound.

## Lower bounds on length-three paths

For distinct planes $B,D$ set $k=|B\cap D|$ and $b=1463$. Write $\Pi$ for the orthogonal projection onto the point contrasts. Its entries and diagonal are
$$\Pi_{BD}=(k-1859/b)/130,\qquad \Pi_{BB}=132/b.$$
Indeed $G=PP^t$ acts by 130 on this space and by 1859 on constants. Let $F$ be the orthogonal projection onto $E^\perp$. The vector $FA e_B$ has squared norm
$$V=240-240^2/b-26^2(132/b)=1536/11.$$
On $E^\perp$ the operator $A-12I$ has norm at most 52. Cauchy–Schwarz on $FA e_B,FA e_D$, followed by adding the two known eigenspace contributions, gives
$$
(A^3)_{BD}\ \ge\
240^3/b-26^3\Pi_{BD}
+12\big((A^2)_{BD}-240^2/b-26^2\Pi_{BD}\big)-52 V .
$$

If $B,D$ share a line, exactly ten lines $\ell$ of $D$ lie outside $B$. For each such $\ell$, the plane $D$ itself contributes to $m_\ell$ in the rooted line count for $B$. The 240 planes disjoint from $B$ cover each of the ten points of $D\setminus B$ precisely 26 times. Among these planes, the number meeting $D$ in a line is $2\sum_{\ell\subset D,\ \ell\cap B=\varnothing}m_\ell$, which is at least twenty. If this number is $u$, then $260-3u$ planes meet $D$ in one point and $240-(260-3u)-u=2u-20\ge20$ avoid it entirely.

For $k=0,1,3$ use the respective lower bounds $2,0,20$ on $(A^2)_{BD}$. Round the resulting length-three bounds using $(A^3)_{BD}\equiv4A_{BD}\pmod8$.

| Size of intersection $k$ | Length-three walks, lower bound | Common disjoint planes, lower bound |
| ---: | ---: | ---: |
| 0 | 1,996 | 2 |
| 1 | 1,776 | 0 |
| 3 | 1,616 | 20 |

For intersecting distinct planes, these walks have four distinct vertices. For adjacent planes, exactly $2\cdot240-1=479$ walks use a repeated vertex, giving at least 1,517 simple paths of length three.

## Upper bound on the disjoint triples

The 1,330 remaining eigenvalues $x_i$ of $A/2$ satisfy $-20\le x_i\le32$, $\sum x_i=1596$ and $\sum x_i^2=51072$. Thus $\sum x_i^3\le32\cdot51072$. Equality would force all $x_i$ to be 0 or 32 while $1596/32$ is nonintegral. Consequently
$$T<\tfrac43(120^3-132\cdot13^3+32\cdot51072)=4,096,400.$$
The rooted identity makes $T$ a multiple of eight. Combining the two estimates,
$$\boxed{1,911,656\ \le T\le\ 4,096,392,\qquad 8\mid T.}$$
