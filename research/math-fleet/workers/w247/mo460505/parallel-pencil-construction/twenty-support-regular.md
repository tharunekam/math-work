# Twenty group supports admit binary projections, and no ternary lifting

A Steiner 2-(66,6,1) design with eleven parallel six-point groups and a group of order six acting regularly on each of them needs **at least 21 distinct six-group supports** for its transverse blocks. This holds for both groups of order six. At 20 supports, exactly five of the 52 possible support arrangements admit binary projections. All forty normalized projections in those five arrangements fail the ternary difference equations.

## The two repeated supports

The [nineteen-support proof](nineteen-support-regular.md) reduces a common regular action to 22 pairs of complementary rows. It excludes 19 or fewer supports. At 20 there are precisely two repeated supports, say A and B, each occurring twice in the 22 base rows. The other 18 supports occur once. Both A and B meet every other support in three points by the [weighted incidence identity](seventeen-support-classification.md). Write C for their intersection, U and V for their two differences, and D for the two points outside their union. The four sizes are 3, 3, 3, 2.

An ordinary support contains $t,3-t,3-t,t$ points in these four parts. The two points of D occur together six times, so six of the 18 ordinary supports have $t=2$. Counting the 24 incidences with the two points of D then gives twelve supports with $t=1$ and none with $t=0$. Six of the $t=1$ supports use the first point of D, and six use the second.

Represent a $t=2$ support by its omitted coordinate of C and its chosen coordinates of U and V. Represent a $t=1$ support by its chosen coordinate of C and its omitted coordinates of U and V. Each of the three families is a six-element subset of a $3\times3\times3$ grid. Every coordinate value occurs twice within each family. For example, if a given C point is omitted $a$ times among the first six supports, its pair counts with the two D points give $a$ occurrences in each of the other two families. Its simple-support replication is eight, which gives $6-a+2a=8$. For U or V, if a point is chosen $b$ times among the first six, it is omitted $b$ times in each of the other two. Its simple-support replication is ten, which gives $b+12-2b=10$.

The sum of the three two-coordinate marginals is two in every cell, for each of the three choices of coordinate pair. For example, the number of ordinary blocks meeting a given pair $(u,v)$ in U and V is $4+M_0(u,v)+M_1(u,v)+M_2(u,v)$, and its prescribed value is six. For a pair in C and U or V, the number including the repeated supports is $8-(M_0+M_1+M_2)$, again prescribed to be six. Conversely these marginal equations give the required pair counts. The program independently verifies all 66 point and unordered-pair counts in each representative.

## Classification and lifting

There are 900 six-element grid tables with the required one-coordinate counts. The three two-coordinate marginals distinguish all 900. Choosing the first two tables determines the third, if it exists. The resulting 24,696 ordered triples fall into 52 orbits under permutations in the three cells, interchange of U and V, and interchange of the two points in D. The relabeling group has order 864 and is the full stabilizer of the unordered repeated-support pair.

The [signed-column checker](seventeen-support-global-interchange.md) then enumerates the normalized binary choices on the 22 base rows. It enforces the three agreements and three disagreements for each shared pair of group columns and the maximum intersection of three for pairs of resulting rows. The following are the only nonempty cases.

| Arrangement index | Normalized binary projections | Dimension after ternary normalization |
| ---: | ---: | ---: |
| 17 | 4 | 0 |
| 39 | 8 | 0 |
| 40 | 8 | 0 |
| 44 | 16 | 0 |
| 49 | 4 | 0 |

The forty projections are normalized presentations and may contain isomorphic copies. For each such presentation the checker reconstructs all 44 binary rows and verifies all row intersections and signed pair multiplicities. A ternary position label is required at each incidence. For each pair of signed groups its three differences must be the three field elements, giving a homogeneous zero-sum equation. Subtracting row and signed-column constants fixes an incidence spanning forest. On every one of the forty presentations the resulting linear system over $\mathbb F_3$ has trivial kernel. The zero assignment repeats the same difference three times, which excludes a Steiner lifting.

## Reproduction

Run `node twenty-support-classification.mjs` and compare the output with [the 52 representatives](twenty-support-classification.json). Run `node twenty-support-regular.mjs` and compare with [the binary and ternary counts](twenty-support-regular.json). A single arrangement can be checked by passing its index as the first argument. For each productive index the single-case invocation also prints one explicit signed-column witness and its complete search depth profile. The [classification source](twenty-support-classification.mjs) and [lifting source](twenty-support-regular.mjs) use ordinary Node.js and the previously archived signed and ternary routines.
