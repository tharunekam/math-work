# An invariant side opposite a fourteen-center cap

Assume fourteen point translations generate an intransitive group in the 133-point geometry. The [line case](fourteen-line-translations.md) and the [first cap reductions](fourteen-translations.md) force a 14-cap \(A\). If \(D\) is a nonempty proper invariant even set and \(q=|D|/2\), then \(q=18\). The action has exactly two orbits, of sizes 36 and 97. The orbit of size 36 is a cap. On it the fourteen center matchings give a connected bipartite graph with sides of size eighteen. Its fourteen side-to-side bijections have relative permutations composed only of 2- and 3-cycles. Exactly five is the largest plane trace of \(A\). These conditions leave open whether such an action or the original 133-point geometry exists.

## The largest two sizes

The previous \(q=26,27\) possibilities have \(h=5\). At any center \(a\), let \(V\) consist of its thirteen directions to the other centers and mark its \(q\) directions of \(D\). The remaining \(R=53-q\) directions are private to neither set. A block through such a remaining direction and a marked direction contains exactly one member of \(V\). It contains at most three marked directions: the only allowed positive sizes are two, three and five, and a five-part leaves no private direction in the six-point block. Thus each remaining direction sees at least \(\lceil q/3\rceil\) distinct members of \(V\) in such blocks. It can account for at most four members of \(V\) on secants containing two or more of them.

Write \(c_j\) for the number of \(j\)-secants to \(V\), \(2\le j\le4\). Each has \(6-j\) remaining directions. Counting incidences between their \(j\) center directions and their remaining directions gives
\[
 c_2+3c_3+6c_4=78,\qquad
 8c_2+9c_3+8c_4\le 4R\le108 .
\]
Subtracting \(4/3\) times the first equality from the second gives \((20/3)c_2+5c_3\le4\). Thus \(c_2=c_3=0\). Every triple of centers spans a five-center plane. This would partition the 364 triples of the 14-cap into groups of ten, which is impossible.

## The invariant set is a cap

Through any center and any point of \(D\), the thirteen planes each contain exactly one of the other thirteen centers, since \(A\) is a cap and each positive plane contains at most two centers. For two centers, the two matchings on their positive plane traces have an alternating 4-cycle, 6-cycle or the full ten-point trace. Both the four- and six-point orbits are cap subsets of the plane in both STS(13) models. The [local checker](fourteen-cap-sides.cjs) verifies all 156 center pairs from the actual two line tables.

If \(D\) contains a line \(N\), then its fourteen centers split into seven pairs in the planes they form with \(N\). Each such plane would have a ten-point trace on \(D\) because the smaller traces contain no line. Outside \(N\) these traces are disjoint, giving \(|D|\ge3+7\cdot7=52\). After the two sizes just excluded, \(|D|\le48\). Thus \(D\) is a cap, which in turn excludes all ten-point positive traces, as a cap in STS(13) has at most six points. All positive center-pair planes now have a single alternating square or hexagon on \(D\).

At each center \(a\), contracting its matching to \(q\) vertices yields thirteen partitions into parts of size two or three, one partition for each other center. Any two contracted vertices lie in exactly one common part. The total number of three-parts is \(N_3=q(q-14)/3\), counting the other vertices twice in a three-part instead of once in a two-part. A point of the original matching graph on \(D\) has fourteen neighbors. A triangle would place its three distinct edge centers in its plane, contrary to the cap condition and the local two-center bound. The vertices of a triangle would be noncollinear since \(D\) is a cap.

The same bounds apply to every even invariant union of orbits. The odd orbit is unique: an involution centered at any member of \(A\) has just that one fixed point, so all odd orbits must contain it. If there were two or more even orbits, their union would be a proper even invariant set of size at least twice the smallest permitted size and more than 48, a contradiction. Consequently the matching graph on \(D\) is connected.

## The 34-point graph

If \(q=17\), the matching graph must be bipartite. Indeed a shortest odd cycle in a triangle-free graph has length at least five, has no chord, and any exterior vertex has at most two neighbors on it: with three or more neighbors, one of the arcs between consecutive neighbors has odd length and the other arcs have total length at least four, giving a shorter odd cycle. Degree counting around the cycle would give \(5\cdot14\le 2\cdot34\).

Each of the fourteen matchings is thus a bijection between two sets of size seventeen. Index the two sides independently and write \(\pi_a\) for the resulting permutation. The relative permutation of two matchings has cycles of length two or three, according to their squares and hexagons. Write \(k_{ax}\) for the number of 3-cycles. It is odd, and for fixed \(a\) the thirteen \(k_{ax}\) sum to \(N_3=17\). Hence \(\sum_{x\ne a}(k_{ax}-1)/2=2\). At least eleven of the thirteen pairs have \(k_{ax}=1\), giving seven transpositions and thus negative relative sign. Each \(\pi_a\) would have at least eleven of the other permutations with opposite sign, impossible among fourteen permutations. This removes \(q=17\).

## The 36-point graph

For \(q=18\), apply Häggkvist's theorem that a triangle-free graph with minimum degree greater than \(3n/8\) admits a homomorphism to the pentagon. Here \(14>3\cdot36/8\). A reference and the general odd-girth statement are given in [Messuti and Schacht, *On the structure of graphs with given odd girth and large minimum degree*](https://www.math.uni-hamburg.de/home/schacht/2015/3n4k.pdf).

If the graph were not bipartite then every link of the pentagon must be used, since deleting a link gives a bipartite path. All its perfect matchings have the same five link counts \(e_i\): for each vertex class \(i\) its fixed size is \(e_{i-1}+e_i\), and this odd cyclic system has at most one solution. The counts are therefore positive, sum to eighteen, and satisfy the simple-graph bounds
\[
        14e_i\le(e_{i-1}+e_i)(e_i+e_{i+1}).
\]
The only tuples are rotations of \((3,3,4,4,4)\), as checked in the [receipt](fourteen-cap-sides.json).

Contract the matching of one center. The number of pairs of its edges lying on disjoint pentagon links is \(\sum_i e_i e_{i+2}=64\). For each such pair there can be at most one edge between its endpoints, because only one pentagon link connects two disjoint links. As every pair belongs to a two-part or three-part, it must occur in a three-part: a two-part is an alternating square and needs two connecting edges. Among the three pairs of a three-part, at most two can have disjoint link types since the disjointness graph of the pentagon's links is another pentagon. The \(N_3=24\) three-parts can consequently account for at most 48 of the required 64 pairs. This proves bipartiteness.

## Counting the small secants through a center

Let \(q=20,21,23,24\), the possibilities left after removing 17, 26 and 27 apart from \(q=18\). At a center \(a\) the two- and three-parts have total counts \(N_2=q(27-q)/2\) and \(N_3=q(q-14)/3\). Of the 169 incidences between the thirteen marked center directions and their thirteen blocks each, these positive parts consume \(N_2+N_3\). Hence all multiple-center secants together have at most
\[
       L=169-N_2-N_3=
       \begin{cases}59&q=20,\\57&q=21,\\54&q=23,\\53&q=24.\end{cases}
\]
This bound counts incidences with their marked directions.

If a plane \(H\) has six centers, take \(a\in H\). Its other five center directions on that plane form one block, and call the eight exterior center directions \(Y\). For each of those five block members, all its remaining center secants partition \(Y\) into \(g_i\) groups of size at most four. Two groups from different partitions meet at most once. Thus \(g_i\ge2\), and if any \(g_i=2\), its \(4+4\) groups require at least four groups in every other partition. Consequently \(\sum_i g_i\ge15\). Each exterior direction is on at least five secants, one to each block member. Total incidences are at least \(5+15+8\cdot5=60\), a contradiction for every listed \(q\).

Suppose now the maximum plane trace is five. At \(a\) let \(c_j\) count secants to its thirteen other center directions of size \(j=2,3,4\). Pair counting gives \(c_2+3c_3+6c_4=78\); their incidence excess over 52 is \(4c_2/3+c_3\le7\). In particular \(c_2\) is divisible by three. At each individual direction, let \(e\) count incident 2-secants and \(d\) incident 3-secants. Counting its twelve other marked directions gives \(e\equiv d\bmod3\). The induced graph of 2-secants and the triples from 3-secants have only the following forms.

* If \(c_2=0\), \(c_3\) is even and at most six; each nonzero triple degree is three or six. Degree six would require twelve distinct neighbors of degree at least three, exceeding the total degree bound eighteen. Thus all positive degrees equal three, so there are \(c_3\le6\) covered vertices. Any such vertex needs six distinct neighbors, impossible. All secants have size four.
* Otherwise \(c_2=3\), and \(c_3=1\) or 3. For one triple, its three points must each have graph degree one; the remaining graph degree three lies at one outside point. The 2-secants form a star from this distinguished point to the three members of the triple.
* For three triples their degree sum nine exceeds the graph degree sum six. The local congruence requires some point of triple degree three and graph degree zero. The three triples thus meet at that point, with six distinct other points. Those six each have graph degree one; their edges form a perfect matching avoiding the three pairs from the triples.

In the second case, the physical center \(a\) and its distinguished companion \(p\) belong together to three different planes with exactly three centers. At \(p\) this can only be the same star case with distinguished companion \(a\): the last case uses six distinct companions in its three-center planes. The three remaining centers in the star are therefore all in the four-center plane determined at \(a\), and also the four-center plane determined at \(p\). The three centers are noncollinear and determine a unique plane. This forces at least five centers into a plane counted as having four.

All exceptional centers must then have the last profile. Each has a distinguished companion in its three different four-center planes. The companion must reciprocate because those same three planes contain both. These unordered pairs of exceptional centers are the vertices of a graph: each four-center plane consists of two pairs, and it gives an edge. Distinct planes cannot join the same two pairs. Every vertex has degree three.

At a given center the six members of its three neighboring pairs are matched by its three three-center planes, always across different neighboring pairs. The three neighbors contribute degree two each to this matching at pair level, hence each pair of neighbors occurs together once. A three-center plane with centers in pair vertices \(P,Q,R\) implies \(P,Q,R\) are pairwise adjacent: its view from each of the three centers places the other two in its neighboring pairs. The neighborhood of every pair vertex is thus complete. The graph is a disjoint union of copies of \(K_4\).

At most fourteen centers are available. There are therefore zero or eight exceptional centers. If there are zero, all 364 triples would be covered by five-center planes in groups of ten. If there are eight, the eight exceptional centers have degree three in the three-center planes and in the four-center planes, giving eight of the former and six of the latter. The number of triples to cover in five-center planes is then \(364-8-4\cdot6=332\), again indivisible by ten.

## Side bijections on eighteen points

In the sole remaining bipartite case, write \(f_0,f_2,f_4,f_6\) for the numbers of partners of a given center whose relative permutation has the indicated number of 3-cycles. These are even because the side size is eighteen. Then \(\sum f_i=13\) and \(2f_2+4f_4+6f_6=N_3=24\); hence \(f_0=1+f_4+2f_6\). Every center has another with which it commutes on the entire even orbit. Relative sign is negative for zero or four 3-cycles and positive for two or six. If a sign class has \(k\) members, \(k-1=f_2+f_6\), giving \(2(f_4+f_6)=13-k\). Both sign classes have odd cardinality. Neither is a singleton: a class of thirteen would have \(f_4=f_6=0\), while its singleton opposite would need \(f_4=6\) and every such four-cycle-count pair has endpoints of opposite signs.

Finally suppose a six-center plane \(H\) occurs at \(q=18\). For \(a\in H\) and \(x\in A\setminus H\), the five distinct companion directions at \(a\) in \(H\) require five nonpositive planes on \(ax\). Therefore \(z\le8\), and \(t_{ax}=k_{ax}/2=9-z\ge1\), where \(k_{ax}\) is the number of 3-cycles. At every center the thirteen \(t_{ax}\) sum to twelve. Their minimum is one for same-sign pairs and zero for opposite-sign pairs. Across \(H\)'s boundary the minimum is one for same signs and two for opposite signs.

If \(H\) contains a positive-sign center, summing its contributions gives \(8+y_-+(h_+-1)\le12\), where \(y_-\) counts outside negative signs and \(h_+\) counts inside positive signs. If the plane contains a negative-sign center, likewise \(y_++h_-\le5\). When both signs occur the two bounds sum to \(14\le10\); for a monochromatic plane its one bound is already contradicted by its six points. Hence \(h=5\).
