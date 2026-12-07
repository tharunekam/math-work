# Two invariant lines determine a common triple of point-orbits

Assume the 133-point Steiner system and its thirteen-point plane condition admit an order-three automorphism. Its eleven stable planes through the fixed point partition the remaining points into eleven groups of twelve. Each group has four physical point-orbits and two three-cycles of directions; each direction cycle carries two physical point-orbits. The 132 transversal direction blocks project to 44 rows on the 22 direction cycles. Each group contains two invariant physical lines away from the fixed point.

**For each invariant line, four sets of ten physical point-orbits partition the forty orbits outside its stable plane. For invariant lines in different stable planes, the two sets containing the other line's orbit have exactly three common point-orbits. Those three are matched to the three projected rows through the pair of distinguished direction cycles.** This geometric constraint applies to arbitrary group-support distributions.

## Four sets of ten

Fix one invariant line $L$ in stable group $i$, with direction cycle $x$. Of the thirteen planes on $L$, one is the stable plane. The remaining twelve partition the 120 points outside it by their ten-point complements to $L$. They fall in four orbits of length three. Indeed, any invariant thirteen-point plane contains the unique fixed point, since thirteen is one modulo three. The union of the complements in a plane orbit therefore consists of ten whole physical point-orbits. Each representative plane has one point in each of these ten orbits.

For each of the four parts, record the number of its physical point-orbits above each of the twenty outside direction cycles. This count is 0, 1 or 2, and its column sum over the four parts is exactly two. At another stable group, the sum on its two direction cycles is 0, 1 or 3, since distinct planes meet in zero points, one point, or a line. Consequently a group contributes either one point to each part, or three to one part, one to another, and zero to the other two. In the latter case the two occupied parts have count one on the same direction cycle, and one of them receives both point-orbits on the other direction cycle.

A projected transversal row through $x$ represents three planes through the fixed point, each containing one different point of $L$. Each of the representative external planes on $L$ meets each of these three planes in that point or in a whole line. For every part, the sum of its recorded counts on the other five cycles of the row is therefore even and at most six. Each part has total count ten.

To enumerate, solve the twelve binary parity equations on the twenty outside cycles. A part uses at most one odd entry at each group. Its number of odd entries is 4, 6, 8 or 10. Four allowed words must sum to zero over the binary field; every cycle has zero or two odd entries and every group is hit. For a group hit twice choose which of its two parts takes the extra pair of points and enforce all integer row and part sums. The checker splits the ten groups into two sets of five for parity enumeration and joins word pairs of equal binary sum.

## The nine cross-products

Take invariant lines $L,M$ in different stable planes. They cannot share a plane; such a plane would be unique, invariant, and consequently one of the stable planes through the fixed point. Each of the three points of $M$ lies on a different plane through $L$. These three planes form the unique part at $L$ containing the physical orbit $M$. The statement with $L$ and $M$ exchanged gives a second orbit of three planes.

Each of the nine pairs consisting of one plane from each orbit meets in the line on one point of $L$ and one of $M$. Its third point lies outside both stable planes. These nine points are distinct. If two different cross-lines had a common third point, their common plane would contain both $L$ and $M$. They give three physical point-orbits, exactly the intersection of the two selected ten-orbit parts. The three directions on the line joining the endpoints lie in the same direction block. The nine cross-pairs of the two direction cycles split into three orbits under the order-three action, one for each of the three projected transversal rows on the pair. Their three midpoint orbits therefore have a matching to those rows, each matched midpoint's direction cycle belonging to its row. This is the invariant-line specialization of the [skew-line six-plane geometry](https://github.com/tharunekam/math-work/commit/fe87040b4b89768aea1e04179afb2f25c2123eff).

If the two selected parts record counts $a_v,b_v$ at an outside cycle $v$, the number of common physical orbits there is between $\max(0,a_v+b_v-2)$ and $\min(a_v,b_v)$. The checker tries the three-row matching with exactly these bounds. For each stable group it allows either of its two direction cycles to represent an invariant line, and allows every legal part table. Remove a choice whenever it has no compatible choice in one other group. If a group empties, existence is impossible. Every deletion uses a necessary condition, even when several globally incompatible choices survive a local test.

## Exact applications

Applied after the [physical palette enumeration](physical-minimum.md), this rule alone eliminates all 5,632 signed binary projections at eleven distinct supports. It gives a physical exclusion independently of ternary label equations.

| Signed projections | No part table at some group | Group emptied by the two-line condition |
| ---: | ---: | ---: |
| 512 | 397 | 115 |
| 1,024 | 561 | 463 |
| 2,048 | 717 | 1,331 |
| 2,048 | 1,105 | 943 |

It also eliminates all 22 [cyclic binary classes](cyclic-binary-shadow.md): two have an initially empty group, and the other twenty are eliminated by the two-line condition. The broader algebraic prohibition on order eleven for a bare 66-point design uses the separate ternary certificate, since the physical planes in this argument belong to the 133-point geometry.

Run the [checker](skew-invariant-lines.mjs) as `node skew-invariant-lines.mjs` alongside the two preceding census files. The [receipt](skew-invariant-lines.json) records every case total.
