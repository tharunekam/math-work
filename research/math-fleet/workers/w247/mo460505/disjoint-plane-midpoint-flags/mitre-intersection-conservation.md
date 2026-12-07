# Counting the same rooted mitres in all three plane-intersection strata

For $h=0,1,3$ write $A_h$ for the total number of incidences consisting of a center $z$, an unordered pair of planes $P,Q$ missing $z$ with $|P\cap Q|=h$, and a line $K$ in one source plane whose reflected image $T_z(K)$ is a disjoint physical line in the other. Count the two reflected lines as an unordered pair. If $n$ of the 1,463 physical planes are noncyclic, then
$$
 A_0=240n+2A_3,\qquad A_1=1200n-3A_3,\qquad 0\le A_3\le360n .
$$

The two disjoint lines and their matching at $z$ form a rooted mitre in one plane $R$. Conversely every one of the $10n$ rooted mitres supplies exactly $12^2=144$ choices of two other planes: take a plane $P$ through its first line $K$, distinct from $R$, and $Q$ through its second line $K'$, distinct from $R$. The given mitre determines the two source-plane roles once the order of $K,K'$ has been fixed. Both planes miss $z$ because each meets $R$ precisely along its designated line.

Fix $P$ on $K$. The thirteen planes on $K'$ partition the thirteen points of $P$ among sections of size zero, one or three. If $m$ of them meet $P$ in a line, the counts of sections of size zero, one and three are $2m,13-3m,m$. The omitted plane $R$ is one of the three-point sections. The alternate twelve planes thus contribute $(2m,13-3m,m-1)$. Write $D$ for the sum of $m-1$ over the twelve choices of $P$. These coplanar partners inside $P$ are disjoint, so $0\le D\le36$. A single rooted mitre contributes exactly
$$ (24+2D,\ 120-3D,\ D) $$
to $(A_0,A_1,A_3)$. Summing gives the identities above and $A_0+A_1+A_3=1440n$. The local count of ten mitres per noncyclic plane and none per cyclic plane is the [W102 rooted census](https://github.com/tharunekam/math-work/blob/d902b42dd18a2fd493498891af6423b884126a7e/research/lefttosolve/mo-460505/MITRES.md).

Equivalently, make the graph on physical lines where adjacency means that the lines are disjoint and coplanar. Each edge lies on three common-neighbor triangles inside its host plane: of the 26 lines there, precisely three miss both given lines. Common neighbors outside the host are counted by $D$. Each type-C edge has one rooted mitre. Hence $A_3$ counts the outside common neighbors on all type-C edges, with their multiplicities. If $A_3=0$, each such edge has global codegree exactly three.

## Two marked moments and large projected intersections

Write $s$ for the number of common directions, so that $k=s-h$ of them switch physical endpoints. For a fixed rooted mitre and one orientation of its lines $K,K'$, consider again the twelve possible partners on each side. Besides the three pairs already matching $K$ to $K'$, every additional switched point $x$ lies outside the host $R$. Its unique row is the plane on $K,x$ and its unique column is the plane on $K',T_zx$. Conversely every one of the 120 exterior points gives one such pair. If $M$ denotes the number of wholly switched lines for a given $(z,\{P,Q\})$, it follows that
$ \sum M(s-h-3)=1200n. $
In fact for each mitre the two $12$ by $12$ matrices with entries $h$ and $s-h-3$ both have every row and column sum ten.

There is a second double count. At a root $z$, for each of its 66 rays $e$ let $m_e$ be the number of rooted mitres using that ray to pair points of their two lines. For a host plane $R$ let $m_{Re}$ be the corresponding count restricted to $R$. Two mitres in different hosts using the same ray pair the same two physical points $a,b$. Their lines through $a$ are distinct and span one exterior plane $P$; the two lines through $b$ span another $Q$. Neither plane contains $z$: the lines from its two different host planes would then lie in the same plane through $z$ and one base line. The two planes are distinct for the same reason. The two matched lines in $P$ meet at $a$ and cover five switched points. Conversely any pair of intersecting, wholly switched lines in one of the two source planes gives a unique pair of rooted mitres in distinct host planes sharing the ray $zab$. Counting source planes as an unordered pair, the number of these marks at root $z$ is exactly
$ C_z=\sum_e\binom{m_e}{2}-\sum_{R,e}\binom{m_{Re}}2 . $
The cyclic model has no rooted mitres. In the noncyclic model, six roots have none, four have one, and three have two. When there are two, they share exactly two rays. Thus the second sum contributes exactly $6n$ over all roots. The first sum has 8,778 bins and total multiplicity $30n$. With $q=\lfloor30n/8778\rfloor$ and $r=30n-8778q$, convexity yields
$ \sum_z C_z\ge(8778-r)\binom q2+r\binom{q+1}2-6n . $
This forces a five-switched-point match when $n\ge366$ (already $\sum_z C_z\ge24n-8778$). When all 1,463 planes are noncyclic, it forces at least 79,002 pairs of intersecting switched lines, counted with their centers and plane pairs.

If all off-diagonal projected intersections have size at most five, then $A_3=0$. In this case a marked pair counted by $C_z$ has exactly five switched points and no fixed point. Five points contain at most two Steiner triples, so every such occurrence uses both marks of a single disjoint $(0,5)$ cell. If $t$ is the number of rooted mitres at $z$, there are $24t$ disjoint marked incidences and hence $C_z\le12t$. The 66 values $m_e$ sum to $3t$. The same-host overlap correction is at most $2\lfloor t/2\rfloor$. Minimizing their binomial sum over integer values and checking $0\le t\le286$ gives **$t\le212$**. In particular a root at which each of the 143 planes exhibits two mitres forces some overlap of at least six. The [local and arithmetic replay](mitre-intersection-conservation.cjs) checks the common-ray overlap in both models and the integer ceiling.

## The five-direction fractional example revisited

The [previous signed moment example](cross-center-flag-moments.md) put every line-intersecting row at projected intersection size at most five. With three physical points shared, this permits at most two switched points, so $A_3$ must vanish. Its mean of $4g$ reflected lines per disjoint plane pair, with $g=n/1463$, gives $A_0=480n$. This violates the new equality whenever $n>0$.

The following replacement keeps the off-diagonal projected intersections at most five and passes the conservation test. It also satisfies the previously stated aggregate physical-line reciprocity inequality, the parity constraint on degree-zero and degree-three windows, and all 105 signed harmonic inequalities. These are fractional incidence counts.

| Number $m$ of coplanar partners for an exterior line | Numbers $b,c$ of type B and C partners | Windows per first plane |
|---:|:---:|---:|
| 0 | 0, 0 | 2 |
| 1 | 0, 0 | 402 |
| 1 | 1, 0 | $714-240g$ |
| 1 | 0, 1 | $240g$ |
| 2 | 2, 0 | $267+360g$ |
| 2 | 0, 0 | $735-360g$ |

The sum of window frequencies is 2,120, their total degree is 3,120, and the B and C totals are $1248+480g$ and $240g$. All type-C windows have degree one, giving $A_3=0$. The two degree-two counts can be grouped into monochromatic noncoplanar line triangles, since their global counts are multiples of three. The [pencil reciprocity inequality](mutual-line-pencils.md) requires $470\le1075g+\sum p$ after division by 1,463; this table gives $\sum p=3(402)+6(2)=1218$. These statements concern the global inequalities and do not supply individual rows or pencils.

The [arithmetic checker](mitre-intersection-conservation.cjs) uses two global averaged endpoints, with either all planes cyclic or all planes noncyclic. In the noncyclic endpoint each root has the average local distribution of the thirteen possible roots of its planes. This means 66 planes with zero rooted mitres, 44 with one, and 33 with two, giving 110 mitres at the root. At the level of these marginals one can give every ray five mitres, from three single hosts and one double host. Then $C_z=66(\binom52-1)=594$, attaining the global lower bound.

In the normalized table (frequencies per reference exterior plane at a root), mark $11g/5$ disjoint cells of size three with one mitre, and $9g/10$ disjoint cells of size five with two intersecting mitres each. In the singleton stratum mark $18g/5$ cells of size four and $82g/5$ cells of size five, one mitre each. No line-intersection cell carries a mark. This gives $4g$ disjoint and $20g$ singleton marked incidences, with $20g$ additional switched-point incidences at marked cells. The double-marked cells contribute the required 594 unordered occurrences per root at $g=1$ after multiplying the normalized count by $1320/2$.

The checker constructs the entries in twentieths and verifies the physical, signed, and overlap moments, the marked-cell capacities, both additional marked counts, the aggregate window collision totals and the existing signed Johnson energy test. The [two averaged endpoint receipts](mitre-intersection-conservation.json) have the five prescribed zero levels and positive values at the other 100 levels. Convex mixing supplies the corresponding global averaged fractional data. The mean number of reflected noncollinear triangles per disjoint ordered pair is $25+2g$. The [touching-double count](touching-projection-six.md) proves that no actual geometry realizes this maximum of five: at every root some line-intersecting exterior planes share at least six directions. These fractional examples isolate a gap in even the enlarged signed and opposite-mitre conditions.
