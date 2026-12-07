# Exterior directions meeting projected secants

Fix an external plane $P$ and a point $z$ outside it. Write $U$ for the projection of $P$ onto the 66 directions at $z$. For a direction $y$ outside $U$, let $m_y$ count the direction blocks through $y$ meeting $U$ in three points. Each of its thirteen blocks meets $U$ in zero, one, or three points, and the blocks through $y$ partition $U$. The numbers of secants, singletons and empty blocks through $y$ are therefore $m_y$, $13-3m_y$ and $2m_y$. In particular $0\le m_y\le4$. The 26 secants each contain three exterior directions, so $\sum m_y=78$.

At most **nine** of the 53 exterior directions meet three projected secants, at most **four** meet four, and at most **fourteen** meet none. This restricts the choices of the four outside directions in every [proper nine-point overlap](nine-directions.md). Each of those four must meet exactly three secants.

## An exact sum of squares

Let $M$ be the incidence matrix with 66 direction rows and 143 direction-block columns. Then $MM^\mathsf{T}=12I+J$ because the replication number is thirteen and every pair is in one block. The orthogonal projection onto the row space of $M$ is
\[
\Pi=\frac{1}{12}\left(M^\mathsf{T}M-\frac{6}{13}J\right).
\]
Indeed $(12I+J)^{-1}=(I-J/78)/12$ and every column has six entries equal to one.

Let $e$ indicate the 26 blocks missing $U$. Set $m_y=0$ on $U$. Then $Me=2m$. For a direction block $B$, define
\[
w_B=6+6e_B-\sum_{y\in B}m_y .
\]
Since $w=6(I-\Pi)e$, its squared norm is
\[
\sum_B w_B^2=1872-12\sum_y m_y^2.
\]
Thus $\sum m_y^2\le156$. At least 39 directions have positive $m_y$ by Cauchy–Schwarz.

Let $a_i$ count the 53 exterior directions with $m_y=i$, and write $h=a_0$, $c=a_3$, $d=a_4$. The two identities $\sum a_i=53$, $\sum i a_i=78$ give
\[
a_1=28-2h+c+2d,\qquad a_2=25+h-2c-3d,\qquad
\sum_B w_B^2=24(14-h-c-3d).
\]
In particular $h+c+3d\le14$. If a secant or singleton block has only odd $m_y$ among its exterior directions, $w_B$ is odd because there are three or five such directions. A direction with respective values $0,2,4$ accounts for $0,2,4$ secant incidences and $13,7,1$ singleton incidences. By counting the blocks containing at least one even exterior value,
\[
\sum_B w_B^2
\ \ge\ (26-2a_2-4d)+(91-13h-7a_2-d).
\]
Substitution and division by two give $21c+47d+h\le222$, giving $c\le10$ and $d\le4$. When $d=4$ this also gives $c\le1$.

## Pair counts for subsets of exterior directions

For any $t$ exterior directions with total secant degree $s$, their incidences with empty, secant and singleton blocks total $2s$, $s$ and $13t-3s$. Two selected directions occur together in exactly one block. If $j=qb+r$ with $0\le r<b$, the least number of pairs created by $j$ incidences in $b$ blocks is $F(b,j)=b\binom q2+rq$. This follows by moving one incidence from a larger block to a smaller one whenever their sizes differ by at least two. Therefore
\[
 F(26,2s)+F(26,s)+F(91,13t-3s)\le\binom t2.
\]
The ten largest exterior degrees sum to at most 29. A total of 30 already creates at least 42 pairs in empty blocks and four in secants, exceeding $\binom{10}{2}=45$. A larger total only increases those two terms. The five largest sum to at most 18, since $F(26,38)=12>10$. The six largest sum to at most 20, since $F(26,42)=16>15$.

| Number $d$ of exterior directions meeting four secants | 0 | 1 | 2 | 3 | 4 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Upper bound on the number $c$ meeting three secants | 9 | 7 | 5 | 2 | 0 |

For $d=0$, ten degrees of three violate the ten-point bound. For $d=1$, nine threes already suffice for a violation, and eight threes leave $a_2=6+h$ twos, so a tenth degree of at least two fills the forbidden total. For $d=2$, seven threes already give 29 on nine points and at least one further positive degree exists by $\sum m_y=78$. Six threes leave $a_2=7+h$ twos, again giving ten points of total 30. Three fours and three threes violate the six-point bound; four fours and one three violate the five-point bound. Five fours directly violate the five-point bound. In particular every proper nine-overlap requires $d\le2$, since its four new directions meet exactly three secants.

## The fourteen-hole equality case

If $h=14$, then exactly 39 directions have positive $m_y$, Cauchy–Schwarz is sharp, and all 39 have $m_y=2$. The norm vanishes. Thus on a singleton block exactly three of the five exterior directions have $m_y=2$; its other two are holes. On an empty block all six directions have value two, and on a secant block all three exterior directions have value two. Hence the fourteen holes form a cap. Every secant of this cap is a singleton block on $U$, and their 91 pairs give all such blocks.

For each point of $U$, its seven singleton blocks pair up the fourteen holes, since every hole is on a unique block with the point. The thirteen points of $U$ therefore give a one-factorization of the complete graph on the holes. The 52 blocks disjoint from the cap form a 6-regular configuration on the other 52 points, because each of those points lies on seven cap secants. These 52 blocks meet $U$ in zero or three directions.

## Consequence on physical planes

For a physical line $L$ missing $P$, let $m(L)$ denote the number of lines of $P$ coplanar with $L$. At each of the three points $z\in L$, its direction is outside $U$ and has $m_y=m(L)$. Conversely every exterior direction at an exterior $z$ arises this way. Summing over the 120 choices of $z$ gives
\[
\sum_{L\text{ disjoint from }P}m(L)^2\le120\cdot156/3=6240 .
\]
Exactly $2m(L)$ of the planes on $L$ are disjoint from $P$, by the same partition of the thirteen points of $P$. With $E(P,R)=\sum_{L\subset R}m(L)$ as in [the physical pencil count](physical-pencils.md), it follows that the average of $E(P,R)$ over the 240 planes $R$ disjoint from $P$ is at most $2\cdot6240/240=52$. The previous bound $E(P,R)\le65$ still applies to each individual pair.

The [integer census](exterior-secants.cjs) enumerates the exterior-degree distributions surviving the norm, parity, and subset pair inequalities. For each subset size, the balanced pair bound is convex in its degree sum, so it suffices to test the smallest and largest possible sums. The [native output](exterior-secants.json) retains 223 candidate distributions. Actual realization of any of these distributions requires the remaining incidence and gluing conditions.

The [empty-block reconstruction](empty-block-code.md) proves that the 26 empty blocks distinguish the full projected support and identifies the STS(27) induced by fourteen holes. The [partial class covers](cyclic-arc-completion.md) test cyclic initial configurations through their final unrestricted block-decomposition step.
