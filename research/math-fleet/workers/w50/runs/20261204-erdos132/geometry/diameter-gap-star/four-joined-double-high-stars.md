# Four joined diameter edges with both high unit contacts

Suppose the diameter graph consists of two nonempty stars joined at their hubs, has exactly four edges, and both highest proper leaves are at the second distance from the opposite hub. Then the ordinary Erdős 132 conclusion holds at every order. This extends the complete [five-edge joined-star argument](five-edge-joined-double-star.md).

Normalize the second distance to one and write $a,c$ for the hubs. There are five diameter endpoints $E$, with two proper leaves in one family and one in the other. Outside the already treated larger-gap regime take $1<D<\sqrt2$. The possible unit pairs inside $E$ are the two high contacts and the single low–low pair; write $g\in\{0,1\}$ for the latter. The triangle of sides $D,D,1$ precludes any ordinary–ordinary unit pair by the [three-disk argument](all-joined-double-stars-six-diameters.md). The ordinary sites lie in the four unit disks about $a,c$ and the two high leaves $u,v$. All their unit contacts are incidences with the four defining circles, as strict middle leaves cannot supply unit contacts.

Their intersection $K$ has four distinct transverse switches $x,r,l,y$, with just two defining circles through each. The explicit coordinates and the strict inequalities for the two remaining disks at each switch are in the [four-switch proof](five-joined-diameters-four-switches.md). Let $z$ count unit-inactive ordinary sites and $b_s$ count the occupied switches. All ordinary sites outside $z$ are on the four defining circles, so the total number of unit edges is

$$m_1=2+g+(n-5-z)+b_s.$$

Assume $m_1>n$. If $g=0$, all four switches are occupied and $z=0$. If $g=1$, at least three switches are occupied, $z\le1$, and $z=1$ forces all four to be occupied.

## Bounding the ordinary diameter

Write $e$ for the diameter of the ordinary sites. For $n\ge17$ there are at least two such sites, and $0<e<1$ by the three-disk argument. All $e$-edges with ordinary endpoints form a planar diameter graph. Its vertices among sites on any one defining unit arc can only be the two angular extremes of the selected sites on that arc, since all pair distances are at most $e<1$. When all four switches are occupied, the arc extremes are the four switches. An additional inactive ordinary site is strictly interior to $K$ and cannot be an ordinary diameter endpoint: the entire convex set $K$ has its diameter among the four switches, using the same smooth-arc criterion (the circle center cannot be a partner at the smaller diameter). If exactly one switch is missing and $z=0$, only the two arcs incident to it can require an additional extreme, at most one selected point per such arc. Thus with three switches there are at most five ordinary diameter edges, and with all four there are at most four.

Every diameter endpoint has at most two $e$-neighbors among unit-active ordinary sites by the [supporting-circle theorem](DiameterSupportingContacts.lean). There are at most five $e$-edges within $E$, and a single inactive ordinary site can contribute at most five further edges to $E$. Consequently $m_e\le19$ if $g=0$, $m_e\le20$ if $g=1,z=0$, and $m_e\le24$ if $z=1$.

## Exact spectrum of the fixed sites

For $g=0$ the [earlier ten-distance verification](joined-five-four-switches.mjs) applies to the eight fixed sites and any strict lower proper leaf. This covers $n\le19$.

For $g=1$ put $a=(0,0)$, $c=(D,0)$, and take the singleton high leaf to be $u=(1/(2D),\sqrt{4D^2-1}/(2D))$. The strict lower leaf $b$ in the other family satisfies $|a-b|=D$ and $|b-u|=1$. Its polar argument at $a$ is $\eta-\gamma$, where $\cos\eta=1/(2D)$ and $\cos\gamma=D/2$. The other solution $\eta+\gamma$ is outside the allowed proper-leaf arc: $\eta>\pi/3$ and its upper angle is $2\arcsin(1/(2D))<\pi/3$. Hence

$$b=\tfrac14\bigl(D+\sqrt{4D^2-1}\sqrt{4-D^2},\quad D\sqrt{4D^2-1}-\sqrt{4-D^2}\bigr).$$

The [integer checker](joined-four-two-high-contacts.mjs) and [receipt](joined-four-two-high-contacts-replay.json) give the following uniform lower bounds for the number of distinct distances on these five diameter endpoints together with the specified switches.

| Removed switch | None | $x$ | $r$ | $l$ | $y$ |
|---|---:|---:|---:|---:|---:|
| Symbolically different squared lengths | 17 | 13 | 15 | 15 | 13 |
| Certified different at every $1<D<\sqrt2$ | 15 | 11 | 13 | 13 | 11 |

For each row set the checker fixes as many symbolic lengths as its target. Any failure of the target would make two selected lengths equal, forcing the polynomial norm of their difference to vanish. It removes only the factors at $D=0,\pm1,\pm\sqrt2$, takes the squarefree polynomial, counts all real roots in the enclosing parameter interval by Sturm variations, and evaluates all available lengths with outward-rounded integer intervals at every candidate root. In total it covers 105 comparisons, 62 distinct squarefree norms, and 28 positive candidate-root occurrences. At all other parameters the target rows themselves are distinct. Replay with

    node joined-four-two-high-contacts.mjs

When $g=1,z=0$, eleven distances cover $n\le21$ while $m_e\le20$ covers every $n\ge20$. When $z=1$, all four switches are present, so fifteen distances cover $n\le29$, overlapping $m_e\le24$. The five-edge, the four-edge two-high-contact, and the earlier larger-gap results leave the four-edge configurations with at most one high unit contact as a distinct remaining branch. This conclusion uses exact real algebra and geometric incidence lemmas; the unrestricted problem is still in progress.
