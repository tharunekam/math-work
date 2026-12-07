# Four weighted designs at seventeen supports

In a Steiner triple system on 133 points with thirteen-point planes, an automorphism of order three gives a projection to eleven stable groups. The [physical lower bound](physical-minimum.md) requires the 44 orbits of transversal direction blocks to use at least seventeen distinct six-subsets. This note classifies equality by its weighted incidences alone.

**There are exactly four isomorphism classes of weighted 2-(11,6,12) designs with seventeen distinct supports.** Every one is the superposition of two 2-(11,6,3) biplanes meeting in exactly five blocks. There are two arrangements for the common five blocks up to relabeling. On either arrangement one can weight the two biplanes by 2 and 2, or by 1 and 3. Exchanging the two biplanes is an automorphism of the unweighted arrangement.

| Underlying arrangement | Automorphism group order at weights 2 and 2 | Automorphism group order at weights 1 and 3 |
| --- | ---: | ---: |
| First | 120 | 60 |
| Second | 24 | 12 |

Weights mean the multiplicities of a six-subset among the 44 projected block orbits. In particular, all four constructions attain seventeen for these incidence parameters. A physical direction design would require a further binary and ternary lifting.

## Orthogonal supports of multiplicity four

Each point occurs 24 times and each pair occurs twelve times in the 44 six-sets, counted with multiplicity. Add a twelfth coordinate and write a sign vector for each six-set. Its six incident positions have sign +1, all other positions have sign −1, and the added coordinate also has sign −1. All vectors have coordinate sum zero. The weighted sum of their outer products is $48I-4J$, as follows by counting point and pair frequencies. Testing this identity on the sign vector of a block gives
$$
144m_B+16\sum_{C\ne B}m_C(|B\cap C|-3)^2=576.
$$
Thus $m_B\le4$, and every block of multiplicity four meets every other support in exactly three points.

Let $u$ be the number of blocks of multiplicity four and $a$ the number of multiplicity one. Counting the seventeen supports and their 44 occurrences gives $7+u-2a$ of multiplicity two and $10-2u+a$ of multiplicity three.

## The modular enumeration when there are at most three blocks of multiplicity four

Delete the rows of multiplicity three and record, for each of the eleven points, the subset of the surviving rows containing it. Both the weighted size of this subset and the weighted size of its intersection with any other such subset vanish modulo three. The row weights modulo three are +1 for multiplicities one and four, and −1 for multiplicity two. A feasible list of eleven point columns must satisfy the following further integer conditions.

- Each surviving row occurs at six points, and the surviving rows are distinct.
- Each row of multiplicity four meets each other surviving row at exactly three points.

The [exhaustive checker](seventeen-support-classification.mjs) generates the nonempty column masks of zero weight, in increasing integer order, and assigns each a positive number of occurrences. Up to eleven columns may be used, with zero columns supplying the remainder. When a row already has six occurrences or a prescribed intersection already has three, the program uses this exact upper bound to limit further multiplicities. Prefix symmetry reduces the enumeration. Rows of the same multiplicity with the same incidence on every already chosen mask may be permuted freely. In the lexicographically least ordered list of distinct masks for a solution, the next mask uses the lowest coordinates in each such cell. Otherwise transposing two coordinates reduces the next mask while fixing the prefix, or introduces an even earlier one. Every orbit is therefore represented. The search exhausts every allowed value of $a$ for $u=0,1,2,3$ and gives no feasible exceptional incidence table.

## The remaining short enumeration

Enumerate distinct six-subsets on eleven points, requiring each two to meet in three. At a new row, permute the points with a common previous incidence pattern to retain one representative of each possible intersection with these cells. Normalize the resulting table by taking the minimum sorted list of column patterns over all row orders. There are respectively 1, 1, 3, 3, 4 and 4 types on one through six rows. Their numbers of additional six-sets meeting every chosen row in three are as follows.

| Number of chosen rows | Numbers of available further supports, by type |
| ---: | --- |
| 4 | 13, 13, 13 |
| 5 | 12, 6, 12, 6 |
| 6 | 5, 5, 5, 5 |

If six or more supports have multiplicity four, the first six leave only five additional six-subsets, fewer than the eleven needed. Thus any weighted design on eighteen or more distinct supports has at most three of multiplicity four. Any with thirty-six or more has at most two, since the three row types on three supports leave respectively zero, thirty-two and thirty-two candidates. With exactly seventeen supports and four of multiplicity four one must use all thirteen candidates. None of the three cases has positive weights between one and three satisfying every point and pair count. With five, only the two types with twelve additional supports can work; all twelve must occur. The checker enumerates their weights by integer lower and upper bounds for each point and pair. Each type admits exactly three assignments, corresponding to biplane coefficients (1,3), (2,2), and (3,1). It checks all 55 pairs in both constituent biplanes. Finally it enumerates the permutations of the five common rows and the induced point permutations, giving the group orders above and an explicit exchange of the constituents in both cases.

The [machine-readable result](seventeen-support-classification.json) contains the full two constructions as bit masks, the exchanging permutations, and independent case counts for every modular profile. Run `node seventeen-support-classification.mjs` to regenerate it.
