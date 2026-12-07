# Any fifteen point translations act transitively

Let \(A\) be any fifteen points in the hypothetical 133-point Steiner geometry in which every three noncollinear points generate a plane of order 13. Their point translations generate a transitive subgroup. If \(A\) contains a line they generate the full alternating group, by the supported three-cycle and primitivity argument in [the 21-center proof](twenty-one-translations.md).

Suppose the group is intransitive. Since the ground set has odd size, there is a nonempty proper invariant set \(D\) of even size. Each point translation has its center as its only fixed point, so every center is outside \(D\). A physical plane containing a center intersects \(D\) evenly. On both 13-point plane models the [local invariant-subset calculation](point-translation-transitivity.md) shows that a plane meeting \(D\) contains at most three centers, that three such centers must be collinear, and that a plane with at least two centers can meet \(D\) in four, six or ten points.

For \(b\in D\), the fifteen centers determine fifteen distinct directions at \(b\), since the product of two centers cannot equal \(b\). In the residual \(2\!-\!(66,6,1)\) design on the directions, blocks with three of those directions correspond exactly to the physical lines contained in \(A\). Every point \(a\in A\) lies on at least one such line: its fourteen other centers must fit in the thirteen planes through \(ab\), with any pair in the same plane completing a center line through \(a\).

If no two internal lines meet, the fifteen centers split into five disjoint lines. The fifteen projected directions would then have five 3-secants, ninety 2-secants and zero 1-secants, by counting pairs and incidences. Each of the 51 remaining directions is on an odd secant: summing its thirteen block intersections with the marked directions counts fifteen. The five 3-secants contain just fifteen exterior incidences, a contradiction. Thus two center lines meet. Their twelve exterior pencil parts, each of size ten, have intersections containing at most one ray from their common center. Both the \(D\) side and the complementary side contain at least five of the twelve parts, as detailed in [the 17-center proof](seventeen-translations.md). Hence \(q=|D|/2\) is 25, 30 or 35.

## Incidences and pairs at a center

Fix \(a\in A\) on \(r\) internal lines. Its fourteen other centers occupy \(v=14-r\) distinct directions through \(a\), called center directions here. Exactly \(r\) are full, carrying two other centers, and \(m=14-2r\) are single. The \(q\) directions of \(D\) are disjoint from those \(v\). There are \(R=66-q-v\) other directions. Call a residual block positive if it meets the \(q\) directions. A positive block contains at most one center direction, by the local calculation.

The positive blocks through a full direction partition the \(q\) directions into parts of five, using \(2q\) unordered pairs. The positive blocks through a single direction partition the \(q\) directions into \(z\) parts of sizes \(2,3,5\); write \(K\) for their total number of within-part pairs. Uniqueness of the block on two directions gives
\[
                 2qr+\sum_{\rm single}K\le {q\choose2}.
\]

Each of the \(q\) directions lies on exactly \(u=13-v\) blocks that avoid all center directions. A positive block of this kind with \(k\) of the \(q\) directions contains \(6-k\) of the \(R\) other directions. For each integer \(1\le k\le6\),
\[
                   6-k\ \ge\ 5k-6{k\choose2}.
\]
Summed over these blocks, their \(R\)-direction incidences are therefore at least \(5qu-6({q\choose2}-2qr-\sum K)\). Positive blocks through a single direction use another \(5z-q\) such incidences each single, while the total availability is \(13R\). Consequently
\[
   5qu+12qr+\sum_{\rm single}(6K+5z-q)\le 6{q\choose2}+13R .
\]

## A largest plane trace

Write \(h\) for the maximum number of centers in a plane, so \(4\le h\le13\). For a single direction \(ax\), each of the thirteen other centers is in a nonpositive plane on its physical line, and each such plane holds at most \(h-2\) of them. Thus \(z\le13-\lceil13/(h-2)\rceil\).

Choose a largest plane \(H\) and \(a\notin H\). An internal line through \(a\) has at most one further center in \(H\), and a paired center in \(H\) needs a distinct partner among the other \(14-h\) exterior centers. At least \(\max(h-r,2h-14)\) centers of \(H\) thus give single directions. For such \(x\in H\), the nonpositive planes on \(ax\) must cover the other \(h-1\) centers of \(H\), at most two per plane. This gives \(z\le13-\lceil(h-1)/2\rceil\) for these directions as well.

The two displayed inequalities leave the following possibilities. Each minimum is just over nonnegative \(i,j,k\) with \(2i+3j+5k=q\), \(z=i+j+k\) below the indicated cap and \(K=i+3j+10k\). The supplied [short checker](fifteen-translations.cjs) runs both inequalities independently, using the smaller permissible cost in each one.

| Conditions on \(a\) | Remaining \((h,q,r)\) |
| --- | --- |
| Exterior to a largest plane | \((7,25,1),(7,25,2),(7,30,1),(7,30,2)\) |
| Arbitrary center once \(h=7\) | The same four triples |

Take a center **in** a largest plane. Its six companions in that plane occupy at least \(6-r\ge4\) distinct directions there. For a single direction \(ax\) with \(x\) outside the plane, each of these directions requires a different nonpositive plane on \(ax\), because two directions through \(a\) determine the largest plane itself. Thus \(z\le9\) for at least \(8-2r\) exterior single directions. There is no surviving triple in the table. For example, at \(q=25\) the pair costs of a single direction rise from 20 at \(z\le10\) to 23 at \(z\le9\), and at \(q=30\) they rise from 30 to 39. This proves the assertion. An entire 13-point plane preserves itself under its translations, leaving fourteen as the only undecided cardinality for the sharp universal threshold.
