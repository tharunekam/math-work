# Class 4 reduces to a tight six-cycle and nine possible supports

Consider a maximal triangle-free graph with positive vertex weights totaling one and minimum weighted degree at least one third. Suppose its twelve landmarks have the class-4 adjacency rows in the [census](critical-landmark-census.json), and each vertex sees precisely four landmark positions. Write a type as the integer encoding these four positions in binary. Triangle-freeness means adjacent vertices have disjoint types.

There are eight distinct landmark types. The nonedge between the distinct landmarks 0 and 11 has a common neighbor by maximality. Its unique eligible type is 2369. Thus the nine types
$$
 30,172,225,1554,1696,1793,2124,2322,2369
$$
are present. If these are all the types, original landmarks 0, 1, 2, 5, 9 and 11 induce a six-cycle and every one of the nine types sees exactly two of them.

The remaining sixteen eligible types form the following eight pairs. For the row $(u,v,i,h,j)$, label $u$ does not contain $i$ and $v$ is the sole eligible type disjoint from $u$ containing $i$. The reverse statement holds for $v,h,u$. Consequently if either type occurs, maximality gives actual adjacent representatives $x$ of $u$ and $y$ of $v$. Indeed a vertex of the first type and the indicated landmark are distinct and nonadjacent, so a common neighbor has the partner type.

| $u$ | $v$ | $i$ for $u$ | $h$ for $v$ | third cycle landmark $j$ |
|---:|---:|---:|---:|---:|
|2076|1794|1|4|1|
|2074|228|2|3|2|
|2070|232|3|2|3|
|2062|1808|4|1|4|
|1665|108|5|7|5|
|1569|204|7|5|7|
|1185|786|9|10|9|
|1298|673|9|10|10|

Take any representative $z$ of 2369. In each row the six vertices $0,j,11,x,y,z$ have distinct types and induce a six-cycle. Their edge incidences are determined by the original rows, the three types, and the actual edge $xy$. For a vertex of type $C$ its number of neighbors in this six-cycle is at most
$$
 |C\cap\{0,j,11\}| + [C\cap2369=\varnothing]
 + [C\cap u=\varnothing\ \text{or}\ C\cap v=\varnothing].
$$
The final indicator uses the edge $xy$, since a vertex cannot neighbor both endpoints. The displayed integer is at most two on all 25 types in every row. Summing the six weighted degrees gives at least two. Counting the neighborhoods of the six-cycle weighted by vertex mass gives at most two. Equality forces all six cycle vertices to have degree exactly one third and every positive vertex to have exactly two neighbors on the cycle. This is a six-slot equality witness.

For each of the seven other optional pairs, exactly one member has displayed bound strictly below two. That member is absent. The two-way maximality implication in the table then excludes its partner. Thus every realization has the nine required types, possibly together with the two members of exactly one listed pair. These are nine candidate support shapes. This argument does not require that every candidate shape be realizable.

In the occupied-pair case every term in the neighborhood bound must be achieved at each positive vertex. Since any representative of 2369 works as $z$, all vertices of type 2369 are adjacent to every positive vertex in each of its four disjoint types 30, 172, 1554, 1696. Triangle-freeness therefore forbids all edges between types 30 and 1696 and between types 172 and 1554.

Run `python3 -S verify_class4_forced_six.py` alongside the original census. The [output](class4-forced-six.json) gives all nine induced cycles, the 200 upper bounds for the eight optional cases, both maximality indices and the seven forced absences in each case.
