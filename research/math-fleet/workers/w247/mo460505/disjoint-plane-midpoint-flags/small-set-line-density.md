# Internal line density and the exact 15-point maximum

Let $S$ be a set of $n$ points in a hypothetical 133-point Steiner triple system in which every noncollinear triple generates a 13-point plane. If every plane meets $S$ in at most eight points, and $T$ is the number of physical lines contained in $S$, then
$$
 \sum_{p\in S}r_p^2\le nT,\qquad T\le n^2/9,
$$
where $r_p$ counts the lines of $S$ through $p$.

Every 15-point set contains at most **27** physical lines. It contains 27 precisely when it is a complete plane together with two exterior points whose product lies on the plane. Every 15-point set containing no complete plane has at most **24** lines. In particular the fifteen opposite-pair products of a pentahedron contain at most 24 lines, because [every other plane meets the whole 25-point core in at most eleven](pentahedron-core-traces.md), and the named planes meet the fifteen diagonal points in three each.

## The pencil inequality

For any physical line $L$, its thirteen planes partition the other 130 points into thirteen subsets of size ten. On one such ten-point subset, make an edge for each pair whose Steiner product is on $L$. This is the cubic graph of [the three matchings in a line pencil](../plane-complement-matchings/). Each point of $L$ labels one perfect matching. For either Steiner triple system of order 13 and any of its 26 lines, every subset $Y$ of at most five of the ten exterior points has at least $|Y|$ edges going to its complement. Equivalently, the number of edges internal to $Y$ is at most $|Y|$. The [finite check](small-set-line-density.cjs) examines all $2^{10}$ subsets for each of 52 line tables. The two possible minimum-boundary profiles, listed in order of subset size, are

| Occurrences | Minimum numbers of boundary edges at sizes 0 through 10 |
|---:|---|
| 49 | 0, 3, 4, 3, 4, 5, 4, 3, 4, 3, 0 |
| 3 | 0, 3, 4, 5, 4, 5, 4, 5, 4, 3, 0 |

Choose a line $L\subset S$. In each of its planes $H$ apply the inequality to $Y=(S\cap H)\setminus L$, of size at most five. For $p\in L$, precisely $n-1-2r_p$ points $x\in S\setminus L$ have $px\notin S$. This counts the boundary edges of color $p$. Summing over its three colors and the thirteen pencil planes gives
$$
 \sum_{p\in L}(n-1-2r_p)\ge n-3,
 \qquad \sum_{p\in L}r_p\le n.
$$
Sum the second inequality over the internal lines and apply Cauchy to $\sum_p r_p=3T$. If $T=0$ the assertion is immediate.

## Fifteen points and the equality case

If a plane contains $h\ge9$ points of a 15-set, then every contained line outside the plane uses a different pair of the $15-h$ remaining points. The maximum numbers of lines on an $h$-subset of an STS(13), and the resulting total bounds, are as follows.

| $h$ | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|
| Maximum inside the plane | 8 | 11 | 15 | 20 | 26 |
| Upper bound on the 15-point total | 23 | 21 | 21 | 23 | 27 |

The 27-line option occurs exactly as stated. Such sets exist whenever the ambient geometry exists, since one can select a point $p$ of a plane, an exterior point $x$, and its exterior partner $px$.

It remains to rule out 25 lines when every plane meets the 15-set in at most eight. Equality in the density inequality forces $r_p=5$ for all fifteen points. Equality also holds in every pencil calculation at every internal line. For a physical plane $H$ put $U=S\cap H$ and let $r^U_p$ be the number of lines contained in $U$ through $p$. If $L\subset U$ and $|U|>3$, then the internal edges of $U\setminus L$ correspond to the lines of $U$, other than $L$, meeting $L$. Equality therefore gives
$$
  \sum_{p\in L}r^U_p=|U|.
$$
The verifier examines all subsets of sizes 4 through 8 of both local systems, retains those containing a line for which this identity holds on **every** contained line, and obtains just two possibilities.

| Size of $U$ | Lines | Point degrees | Occurrences in cyclic, noncyclic systems |
|---:|---:|---|---|
| 6 | 4 | 2,2,2,2,2,2 | 13, 8 |
| 7 | 5 | 1,2,2,2,2,3,3 | 39, 24 |

The first is a Pasch. The second is a Pasch and one extra line joining two opposite points of the Pasch to a seventh point.

At each internal line, the twelve other points are partitioned into parts of size three or four. The only possibilities are four threes and three fours. Thus each line occurs exclusively in six-point sections or exclusively in seven-point sections when the section includes a point outside it. Two intersecting internal lines generate a plane and hence have the same type. Their incidence structure is connected, since five internal lines through a point cover eleven of the fifteen points and two disjoint components could not both have eleven points. Thus every line has one common type.

If all sections have size six, form a graph on $S$ joining two points when their Steiner product is outside $S$. Every vertex has degree four. For a line $L\subset S$ and an exterior set point $x$, the Pasch on $L$ and $x$ makes $x$ adjacent in this graph to exactly one member of $L$. Consequently the neighbors of any vertex $x$ form a clique. Otherwise two neighbors lie on a common internal line; this line misses $x$ and has two neighbors of $x$. The graph is therefore a union of three cliques of size five. Every internal line takes one point from each class and all cross-class pairs occur, giving a Latin square of order five. Every two entries in a row lie in an intercalate because their two lines share the row point and generate a Pasch. For two fixed columns, match the entry of the first column in each row to the entry of the second. This permutation of five symbols has no fixed point. Every matched pair also occurs reversed by the intercalate property, making the permutation an involution. Such an involution cannot exist on an odd set.

If all sections have size seven, the number of these section planes is $25\cdot3/5=15$. At a point $p$, let $u_i$ count these planes with local degree $i$. The internal lines through $p$ lie in three section planes apiece. Each pair of these lines generates one section plane. Thus
$$
 u_1+2u_2+3u_3=15,\qquad u_2+3u_3=10.
$$
It follows that $u_3$ is two or three. Each of the 15 section planes has two points of local degree three, forcing $u_3=2$ at every point. Then $u_2=4$, $u_1=1$, and all points lie in seven section planes. Summing pairwise intersections of the fifteen sections gives $15\binom72=315=3\binom{15}2$. Distinct planes share at most three points, so each pair shares exactly three, forming an internal line. But the 25 internal lines belong to three sections apiece, giving only $25\binom32=75$ pairs of section planes, fewer than the required 105.

This excludes both equality cases. Run `node small-set-line-density.cjs` to verify the two local cubic profiles, every local equality section, and the five local line maxima.
