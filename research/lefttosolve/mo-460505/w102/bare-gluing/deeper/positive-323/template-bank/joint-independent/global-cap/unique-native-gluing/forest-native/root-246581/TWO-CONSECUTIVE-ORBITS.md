# Completing the last signed orbit of a ternary vector host

Let $H$ be a three-dimensional vector host in the W102 translation regime. Write $[a]$ for the projective direction of a nonzero vector, and $D([a])$ for the signed displacement attached to that direction. A long displacement $D([u])=t$ prescribes the same $t$ at the three axes $[u],[u+t],[u-t]$. Its projective hole is $[t]$. The complete local classification shows that the three long orbits have distinct diagonal holes and cycle through them. The four axes absent from the three long orbits are short. [Signed vector-host classification](https://github.com/tharunekam/math-work/commit/27522cbf7d0a2620363282caf70daaa10366e8c8)

## Six completions of two consecutive orbits

Suppose $D([u])=t$ and $D([t])=v$ with both values nonzero. Put $A=\{[u],[u+t],[u-t]\}$. The three diagonal directions are $[t]$, $[v]$ and one direction in $A$. Their independence gives $H=\langle u,t,v\rangle$. Since the next orbit starts at $[v]$ and its hole returns to $A$, the signed displacement of $[v]$ must belong to
$$
\{\,\pm u,\;\pm(u+t),\;\pm(u-t)\,\}.
$$
For $d$ equal to $u,u+t$ or $u-t$, the choice of signed value $d$ or $-d$ makes $[v+d]$ and $[v-d]$ the two other long axes of the last orbit. These three unordered pairs are disjoint. This follows by comparing coefficients in the basis $u,t,v$. All six axes lie outside the first two long orbits and differ from $[v]$. Exactly one pair is long and the other two pairs are short. In particular a single previously proved nonshort point in one pair determines the unsigned last orbit and forces four short directions.

All six choices occur in the local signed model. Starting from one such table, the six invertible linear maps fixing $t,v$ and sending $u$ to $\pm u+j t$, $j\in\mathbb F_3$, preserve the first two signed orbits as sets of signed assignments. They carry the final signed displacement to all six alternatives. For a prescribed $D([u])=t$, there are 18 possible $v\notin\langle u,t\rangle$, all realized by the linear maps fixing $u,t$. This gives $18\cdot6=108$ signed local designs for one prescribed long assignment. Counting $13\cdot24$ choices of marked projective input and noncollinear signed output, and dividing by the nine long inputs in each table, recovers 3,744 local signed designs.

## Bare specimen 323 and the assumption $D([112])=1637$

The protected signed orbit $D([35])=112$ has axes $35,135,89$. The second has axes $112,801,944$ and hole $[1637]=832$. The remaining pairs are

| Possible last signed totals | Paired axes |
|---|---|
| 35 or 58 | 855, 890 |
| 89 or 166 | 755, 909 |
| 135 or 189 | 778, 967 |

In the rooted specimen, 890 is nonshort. One direct proof assumes $D([890])=0$. The points $0,890,4$ form a noncollinear triple because the third point through $0,890$ would be 1660. Their generated plane reaches 28 distinct points in 25 ordered joins. The certificate lists the 23 required original signed rules and the 25 joins, each checked by its direction and coordinate sum. The 27-point plane capacity excludes the assumption. This reconstructs one entry of the [earlier unconditional direct census](https://github.com/tharunekam/math-work/commit/190d146d855dcfecfcea94ead9f7d288c0231e00).

It follows that the last signed total at 832 is either 35 or 58, and
$$
 D([755])=D([778])=D([909])=D([967])=0.
$$
These are precisely original native support-19 rows 427 and 428. A separate enumeration in physical coordinates applies all 11,232 invertible basis changes of $H$ to one local signed table. It obtains 3,744 distinct tables, 108 matching the first signed requirement and exactly six matching both. Four of the six give $D([890])=0$. The two remaining tables have the same four short axes and the same nine long axes. They differ in the common signed value on the three arms of the last long orbit.
