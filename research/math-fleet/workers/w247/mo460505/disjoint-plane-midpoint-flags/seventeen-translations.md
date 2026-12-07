# Seventeen centers force transitivity

**Every seventeen point involutions in the hypothetical 133-point geometry generate a transitive subgroup.** This counting proof uses the two local stabilizer tables and the earlier 17-point line bound. The [independent proof at 21 centers](twenty-one-translations.md) gives the exact aggregate density identity and a separate check using colored graphs.

Suppose a nonempty proper even set $D$ were preserved by the involutions at all centers of a 17-set $A$. Every center lies outside $D$. From the [plane stabilizer count](point-translation-transitivity.md), each center $a$ lies on $r_a\ge17-14=3$ internal lines. A plane meeting $D$ contains at most three centers, and three such centers are collinear.

Take two internal lines meeting at $a$ and let $P$ be their physical plane. The plane contains three noncollinear centers and so is disjoint from $D$. For each of these lines $L$, its twelve planes other than $P$ partition the 120 exterior points into twelve ten-point parts. The three line matchings are connected on each such part. Hence $D$ and its complement in those 120 points are unions of complete ten-point parts; both are nonempty, since $|A|>13$ and $A\cap D=\varnothing$.

Identify each pair $\{y,ay\}$ of exterior points as one direction from $a$. Each ten-point pencil part is five such directions. A part from one line and a part from the other can share at most one direction: the physical planes are distinct, and two common directions at $a$ would give more than their possible three intersection points. Each selected five-direction part therefore meets five distinct selected parts of the other partition. This also holds on the complementary side. Among twelve parts at least five and at most seven are selected. It follows that
$$
                |D|=50,60\ \text{or }70.
$$

## A pair budget in the direction design

At an arbitrary $a\in A$, write $q=|D|/2$ and project $D$ to its $q$ directions at $a$, one per pair $\{y,ay\}$. For a full internal line through $a$, its positive pencil parts partition these directions into sets of five. They consume $(q/5)\binom52=2q$ unordered pairs of directions. Here a pair is counted when its unique physical plane through $a$ is one of these pencil planes.

Call $x\in A\setminus\{a\}$ a nonpartner of $a$ if $ax\notin A$. Its direction at $a$ contains no other center. Any plane through $ax$ meeting $D$ contains exactly $a,x$ of $A$, since a third center would have to be collinear with them. The fifteen remaining centers therefore lie in $D$-empty planes on this physical line. Each can hold at most eleven further points, so at least two of the thirteen planes are empty of $D$.

If $z$ positive planes remain, let $t_1,\ldots,t_z$ count the projected $D$ directions in them; they partition the $q$ directions. They consume $\sum\binom{t_i}2$ pairs, bounded below by $q(q-z)/(2z)$. A pair of $D$ directions determines a unique plane through $a$. For different nonpartners its consumed pairs are consequently disjoint, and none is consumed by a full center line. Distinct full lines also have disjoint contributions, because a plane meeting $D$ cannot contain two different center lines. Thus one can add all contributions against the single budget $\binom q2$.

For $q=25$ and 30 each nonpartner costs at least 16 and 26 respectively, using $z\le11$ and rounding up. Since there are $16-2r_a$ nonpartners, the resulting lower bounds on the budget usage are
$$
 50r_a+16(16-2r_a)=256+18r_a>300,
 \qquad
 60r_a+26(16-2r_a)=416+8r_a>435,
$$
where $r_a\ge3$. The only possible size is $q=35$.

At this size every nonpartner costs at least 40 pairs. Indeed the local even intersection with a plane containing two centers can only have size four, six or ten, so each $t_i$ is 2, 3 or 5. For $z\le10$ Cauchy already gives 44. At $z=11$, if $v$ parts have size five, the equations force $2v-2$ parts of size two, and the cost is $37+3v\ge40$.

If a plane $H$ contains $h\ge10$ centers, take $a\in A\setminus H$. A partner of $a$ in $H$ has its product with $a$ among the other $16-h$ exterior centers. Thus at least $2h-16\ge4$ points $x\in H\cap A$ are nonpartners. To cover the other $h-1$ centers of $H$, the $D$-empty planes on $ax$ need at least $\lceil(h-1)/2\rceil\ge5$ members: each intersects $H$ in at most a line through $x$. There are at most eight positive planes, and each such mixed nonpartner costs at least $\lceil35(35-8)/16\rceil=60$ pairs. Count 35 pairs for each of the sixteen other centers as a baseline (an entire line costs 70 for its two other centers). All nonpartners cost at least 40 and the four just found cost at least 60. The required $16\cdot35+4(60-35)=660$ exceeds $\binom{35}2=595$.

All planes must consequently contain at most nine centers. Each $D$-empty plane on a nonpartner line $ax$ can then cover at most seven of the fifteen remaining centers. At least three such planes are necessary, so $z\le10$ and each nonpartner costs at least 44. The budget
$$
          70r_a+44(16-2r_a)\le595
$$
forces $r_a\ge7$ at every center. The 17-set would have at least $\lceil17\cdot7/3\rceil=40$ lines, contradicting the [17-point upper bound of 32](sixteen-point-extremum.md). This rules out every nonempty proper invariant even set and proves transitivity.

If the centers also contain a physical line, their group is $A_{133}$ by the [supported three-cycle and block argument](twenty-one-translations.md). For a set of centers containing no physical line there is a separate threshold of fifteen: a hypothetical invariant even set would allow at most one further center per plane on $ab$ for $b\in D$, so at most fourteen centers in all.
