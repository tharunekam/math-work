# A linear cover bound from the third distance

Let $D>1$ be the diameter of a finite planar set $A$, after normalizing the second distance to one. Let $E$ be the set of all $h$ diameter endpoints. The other sites are called ordinary. Choose any vertex cover $Q$ of the unit-edge graph induced by the ordinary sites, consisting only of sites incident with an ordinary unit edge. Write $C=E\cup Q$ and $c=|C|$. If a third distance exists and both the second and third distances occur more than $n=|A|$ times, then

$$n\le 7c+h-3\le 8c-3.$$

In particular, every failure of the ordinary Erdős 132 assertion has $h+|Q|\ge\lceil(n+3)/8\rceil$. For $n\ge6$ the existence of a third distance also follows from the planar two-distance maximum of five sites. The argument uses the actual three largest distances and places no lower bound on either ratio.

## Unit incidences

Let $Z$ consist of the unit-inactive ordinary sites, with $|Z|=z$. They are outside $Q$. Every ordinary site lies in every closed unit disk with center in $C$. For any finite sample in $k$ equal disks the number of incidences with the defining circles is at most its cardinality plus $k$, by the [equal-disk boundary count](disk-boundary-diameter-cover.md).

Count on the sample of ordinary sites outside $Z$. This counts every endpoint-to-ordinary unit edge once and each ordinary-to-ordinary unit edge at least once, since $Q$ covers every such edge. Among $E$ itself, a given prescribed length below $D$ occurs at most $h$ times: each endpoint has at most two partners among diameter endpoints, by the [supporting-circle theorem](DiameterSupportingContacts.lean) applied to the radius-$D$ disks of $A$. Hence

$$m_1\le h+(n-h-z)+c=n+c-z.$$

If $m_1>n$ then $z\le c-1$. More precisely, if there are $f$ unit edges inside $E$, and $u$ inside $Q$, then $z\le c+f-h-u-1$.

## The third distance

Let $r<1$ be the global third distance and $P=A\setminus C$. No pair from $P$ realizes $D$ or $1$, so all $P$-distances are at most $r$. Every member of $P\setminus Z$ lies on one of the $c$ unit circles about $C$: by unit-activity it has a mate in $E$ or $Q$. On any such circle the selected $P$-sites span an arc of length strictly smaller than a sixth of the unit circumference, since every chord between them has length at most $r<1$. If a strict angular intermediate site had an $r$-mate in $P$, that mate would be at distance at most $r<1$ from the two angular extremes. The elementary strict arc inequality would make its distance from the intermediate site less than $r$. Thus at most $2c$ sites of $P\setminus Z$ can participate in an $r$-pair within $P$. Any such pair is diametral in $P$, so the planar diameter graph bound gives at most $2c+z$ internal pairs. This includes the case of no such pairs.

There are at most $h$ internal $E$-pairs of length $r$. Each $p\in C$ has at most two $r$-neighbors among *all unit-active ordinary sites*, including those in $Q$. To see this, use the finite [supporting-circle theorem](DiameterSupportingContacts.lean) with the unit disks about every member of $A$. All ordinary sites are inside these disks and each selected unit-active ordinary site touches a defining circle. If $p\in E$, take a diameter mate $a$ as its support: all defining centers are within $D$ of $a$ and every ordinary site is within one of $a$. If $p\in Q$, take its ordinary unit mate $a$: all defining centers are within one of $a$. In both cases the strict inward inequality $1<r^2+|p-a|^2$ holds. This accounts for all pairs between $C$ and the unit-active ordinary sites, with cap $2c$ even allowing overlap.

Finally, every $z_0\in Z$ lies in every closed **radius-$r$** disk about the points of $C$. Indeed the only distances above $r$ are $D$ and one, and $z_0$ has neither. Applying the same equal-disk boundary bound at radius $r$ accounts for at most $z+c$ pairs between $C$ and $Z$. Adding all four contributions gives

$$m_r\le(2c+z)+h+2c+(z+c)=5c+h+2z\le7c+h-2.$$

Taking $m_r\ge n+1$ gives the claimed bound.

## Odd cycles and two-rank covers

If the graph of the top two distances on $E$ contains an odd cycle, no ordinary unit pair is possible. Indeed the line of any ordinary unit pair strictly separates the endpoints of every such edge, by the [half-lens separation](DiameterHalfLens.lean); its endpoints are disjoint from $E$. Taking $Q=\varnothing$ gives $h\ge\lceil(n+3)/8\rceil$. In particular this applies to every nonbipartite diameter graph. More generally, if a top-two odd cycle has $t$ ordinary vertices then its ordinary vertices that possess an ordinary unit mate give an admissible $Q$ of size at most $t$. Otherwise the line of an ordinary unit edge disjoint from the cycle would strictly separate each edge of the cycle, which is impossible. Consequently $h+t\ge\lceil(n+3)/8\rceil$.

A diameter vertex cover of size $k$ among the diameter endpoints satisfies $h\le7k-1$ when the second distance is frequent, by the effective-center count in the [cover and odd-cycle analysis](two-rank-odd-cycle-cover-bound.md). Thus a nonbipartite diameter graph in any failure satisfies $n\le56k-11$. Every diameter odd cycle is itself a vertex cover, since a diameter edge disjoint from it would properly cross every cycle edge. In particular its length is at least $\lceil(n+11)/56\rceil$. For a top-two odd cycle with $t$ ordinary vertices the bound gives $n\le56k+7t-11$.

There is also an unconditional matching consequence. For any vertex cover $T$ of the **union** of the two largest distance graphs, the $f$ members of $T$ lying in $E$ cover all diameter edges. Its $q$ ordinary members incident with an ordinary unit edge cover the ordinary unit graph. Thus $h\le7f-1$ and the preceding theorem gives $n\le 56f+7q-11\le56|T|-11$. The endpoints of any maximal matching form a vertex cover. Every maximal matching of the top-two union in a failure therefore contains at least $\lceil(n+11)/112\rceil$ edges, including when that union is bipartite.

These are paper deductions using the ordinary planar diameter bound, equal-disk boundary excess, angular extremality on a short circle arc, and the supporting-circle theorem. The original unrestricted conjecture remains open.
