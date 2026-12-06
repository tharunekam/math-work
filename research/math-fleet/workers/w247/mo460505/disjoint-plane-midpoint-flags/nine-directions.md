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
