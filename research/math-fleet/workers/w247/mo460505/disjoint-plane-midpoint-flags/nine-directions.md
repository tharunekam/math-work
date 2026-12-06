# Direction supports with nine common points

Fix a point $z$ of the proposed 133-point space. Its 66 directions are the lines through $z$. Each plane on $z$ contributes a block of six directions. Every pair of directions is in exactly one block. For a plane missing $z$, its projection is a 13-set meeting each direction block in zero, one or three points. The triples obtained as intersections are the 26 lines of an STS(13). These properties are established in [W102's projection construction](https://github.com/tharunekam/math-work/blob/d902b42dd18a2fd493498891af6423b884126a7e/research/lefttosolve/mo-460505/CONSTRUCTION.md).

## An intersection gap

Any two distinct projected supports $U,V$ have at most nine common directions. In fact the argument applies to any two 13-sets with the stated intersection property in any linear space.

Put $s=|U\cap V|$ and choose $a\in U\setminus V$. The six local lines through $a$ partition the other twelve points of $U$ into pairs. At least $s-6$ of the pairs have both endpoints in $U\cap V$. For each such pair its ambient block contains $a$ and its third point $b$ in $V$. This third point does not belong to $U$, since the three $U$-points in that block are already accounted for. Distinct pairs on the six lines through $a$ produce distinct points $b$ because the ambient block on $a,b$ is unique. Thus $s-6\le13-s$, giving $s\le9$.

If two physical planes have intersection size $h$ and both miss $z$, each common direction contributes either a common physical point or a pair of opposite physical points. Consequently their number of opposite pairs is at most $9-h$ for distinct supports and equals $13-h$ for equal supports. For disjoint planes the possible counts therefore omit 10, 11 and 12.

## A compatibility test at nine

Identify the nine common directions in the two models via a bijection. Their contained triples must agree. For each pair of common directions whose local third point is outside the nine, record its third point in $U$ and its third point in $V$. No ordered pair of recorded points can occur twice. Such a repetition would place both recorded points in two distinct ambient blocks. Each shared pair with unmatched thirds is the only common pair in its block.

The [finite census](nine-directions.cjs) tests all nine-subset orbit pairs and all bijections compatible with their internal lines and distinct recorded pairs. The cyclic and noncyclic STS(13) have 21 and 133 orbits of nine-subsets under their automorphism groups, respectively. In the same-type rows the two orbit positions are ordered.

| Source and target type | Orbit pairs with matching internal degrees | Survive with seven internal lines | Survive with eight internal lines |
| --- | ---: | ---: | ---: |
| Cyclic, cyclic | 155 | 1 | 2 |
| Cyclic, noncyclic | 934 | 0 | 2 |
| Noncyclic, noncyclic | 5,767 | 1 | 23 |

This yields a local necessary condition. A pair of planes of different type matching in nine directions preserves exactly eight internal lines. Seven are possible in the partial-map test only for matching plane types. The census [output](nine-directions.json) can be reproduced with `node nine-directions.cjs`.

## Charging high matches to actual mitres

For physical planes $P,R$ disjoint, each common line of three matched directions gives a mitre in the plane through those directions and $z$. The two lines in the mitre lie in $P$ and $R$, with all three corresponding point pairs opposite at $z$. Different common lines use different root planes. An equal-support disjoint pair uses 26 mitres, as in [W102's earlier equal-support count](https://github.com/tharunekam/math-work/blob/d902b42dd18a2fd493498891af6423b884126a7e/research/lefttosolve/mo-460505/MITRES.md). The census extends this accounting to proper nine-point overlaps.

For fixed $z$, let $F$ be the number of unordered disjoint plane pairs with 13 matches. Let $H_{=}$ and $H_{\ne}$ count unordered pairs with nine matches, separated according to whether the two plane types are equal or different. If $M(z)$ is the number of local mitres rooted at $z$, then

$$26F+7H_{=}+8H_{\ne}\;\le\;12M(z).$$

To see the factor twelve, fix a rooted mitre and designate one of its two lines as first. It lies in twelve planes $P$ outside its root plane. For any fixed $P$, at most one partner $R$ containing the second line can have nine or more points in the reflected 13-set $t_z(P)$. Two such partners would have at least five common points, and distinct planes meet in at most three. Each charged unordered pair selects its member containing the first line uniquely. Summing over $z$ gives the right side at most $120n$, where $n$ is the number of noncyclic physical planes, since each has ten mitres and a cyclic plane has none.

## Blocks avoiding two projected supports

Let $k$ be the number of the 143 direction blocks empty on both supports. Each admissible support $U$ has exactly 26 empty blocks (26 secants and 91 singletons account for the others). Let $S=U\cap V$, $s=|S|$, and let $l$ count induced lines entirely in $S$. For $b\in V\setminus U$ denote by $t_b$ the number of $V$-lines on $b$ with their other two points in $S$. Each produces a distinct $U$-secant through $b$. If $m$ is the number of $U$-secants on $b$, the 13 blocks through $b$ partition $U$ into $m$ triples and $13-3m$ singletons; exactly $2m$ of them avoid $U$.

Let $r_B$ count $V$-lines contained in $V\setminus U$. A block empty on $U$ and meeting $V$ contains either one or three points of $V\setminus U$. The latter blocks come from at most $r_B$ lines and each produces two extra incidences in the sum over $b$. Thus $26-k\ge2\sum_b t_b-2r_B$. Counting local lines of $V$ by their intersection size with $S$ gives $\sum_b t_b=\binom{s}{2}-3l$ and $r_B=26-6s+\binom{s}{2}-l$. Consequently

$$k\le78-12s+4l.$$

In particular $l\ge2,5,8$ for $s=7,8,9$ respectively. At nine the complement of $S$ in $V$ has four points and $r_B=8-l\ge0$, so $l=8$ and the four missing points contain no line. The same holds on the $U$ side. This excludes the seven-line cases that pass the partial-map test in the table above. A physical nine-match pair always uses eight rooted mitres, irrespective of its plane types.

At nine the number $k$ is exactly two. Each missing $b$ lies on three $V$-lines with two common points: the other three missing points occur on three distinct lines through $b$. Each gives a forced $U$-secant through $b$. Any further $U$-secant containing $b$ must contain exactly one common point and two points of $U\setminus V$ (that complement contains no line). It thereby contains two points of $V\setminus U$, since it meets $V$ in a local triple. The total number of $U$-secant incidences on the four missing $b$ therefore has the form $12+2q$. Every $U$-empty block meeting $V$ contains exactly one missing $b$, since $r_B=0$. Hence $26-k=2(12+2q)$. This forces $q=0$ and $k=2$.

It follows that the previous rooted inequality strengthens to $26F+8(H_{=}+H_{\ne})\le12M(z)$. The earlier finite census describes the constraints from the two local STS(13) models, and the empty-block argument supplies the additional obstruction from the ambient direction design.


## The seventeen directions in a nine-overlap

Put $A=U\setminus V$, $B=V\setminus U$ and $D=A\cup B$. The eight directions in $D$ form a cap: every direction block contains at most two of them. The entire 17-point configuration has the following intersection profile.

| Size of the block intersection with $U\cup V$ | 0 | 1 | 2 | 3 | 4 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Number of direction blocks | 2 | 105 | 4 | 20 | 12 |

The eight internal lines of the common nine form blocks meeting the union in three shared directions. The other twelve pairs of shared points yield blocks with two shared points, one point of $A$ and one of $B$. Distinct such blocks have different ordered pairs in $A\times B$. Each point of $A$ or $B$ occurs in three of these pairs, since the other three points of its missing four-set lie on different local lines through it. The four unused pairs of $A\times B$ are consequently a perfect matching.

Each of the six pairs within $A$ is on a local line with a shared point, and that block contains no member of $B$ by the absence of additional secant incidences proved above. The same holds for the six pairs within $B$. A block on one of the four unused $A\times B$ pairs cannot have a shared point: it would either contain a forced pair of shared points or coincide with one of the forbidden secants containing two $A$ points and two $B$ points. It cannot have a second point of $A$ or $B$, since either would force a local triple. This accounts for all blocks meeting the union at least twice and proves the cap property. The two empty blocks are already known, leaving 105 singleton intersections.

The twelve nonmatching $A\times B$ pairs each have two shared points on their secant, and the twelve within-side pairs each have one. These are 36 incidences of the nine shared directions with secants of the eight-cap. A shared direction can be on at most four cap secants, since these pair off disjoint cap points. Thus every shared direction lies on exactly four secants, and their pairs partition all eight points.


## Other directions and triangles of supports

Let $X=U\cap V$ have size nine. For a direction $y$ outside $U\cup V$, write $j=m_U(y)+m_V(y)$ using the [exterior secant degrees](exterior-secants.md). Let $k_y$ be the number of the two common empty blocks through $y$. Of the thirteen blocks through $y$, exactly $13-2j+k_y$ meet both supports, by inclusion-exclusion. At least three of these blocks are needed to contain the nine points of $X$, since each contains at most three. Consequently $j\le5$ except possibly at the intersection of the two common empty blocks. There $j=6$ forces exactly three blocks through $y$ to meet both supports. Each contains a triple of $X$ and the three triples partition $X$.

The graph whose vertices are the distinct projected supports at $z$, with edges joining pairs having nine common directions, is triangle-free. To prove this, suppose $U,V,W$ form a triangle and put $t=|U\cap V\cap W|$. Inside $U$, the two sets of nine directions have at least five common directions. There are $t-5$ directions in $U\setminus(V\cup W)$. Each has secant degree three against $V$ and against $W$. By the preceding paragraph at most one direction outside $V\cup W$ can attain total degree six, so $5\le t\le6$.

If $t=5$, the eight directions in $V\mathbin{\triangle}W$ all belong to $U$. They form an eight-cap in the ambient direction design, hence also in the local STS(13) on $U$. Even a seven-cap is impossible there: its 21 pairs require their third points among the six complementary points, and each complementary point pairs at most three of the seven.

If $t=6$, let $u$ be the unique point of $U$ outside $V\cup W$. Exactly three blocks through $u$ meet both $V$ and $W$, and they partition the nine directions of $V\cap W$ into triples. Together they cover the six triple-common directions, with at most two on any one block because $u$ is already in $U$. Thus each contains two triple-common directions and gives a line of $U$ through $u$. The other three local lines of $U$ through $u$ pair the six remaining directions, three from $U\cap(V\setminus W)$ and three from $U\cap(W\setminus V)$. A mixed pair would produce a fourth block through $u$ meeting both $V$ and $W$. The two three-sets cannot each be partitioned into pairs. This rules out $t=6$ as well.

In particular a fixed nine-set lies in at most two distinct projected supports. The argument allows several physical planes to have the same full projection.
