# Twelve equally weighted colours

The exact maximum for a tetrahedron-free template on twelve equally weighted colours is 960/1728 = 5/9. It is attained by three cyclically oriented blocks of four vertices. The direct witness check counted all 1,728 ordered triples and tested all 20,736 ordered quadruples. Splitting a colour into equally weighted clones gives the same upper bound for arbitrary weights with denominator twelve.

Write E for accepted ordinary triples, A for repeated-colour arcs, and d_i for outgoing arc counts. The ordered numerator is 3(2E+A). All outgoing forks have distinct three-vertex supports and forbid an ordinary triple. Thus E+Σ choose(d_i,2)≤220. If 2E+A≥321, convexity at fixed A forces E≥135. Some eleven-vertex deletion then has at least ceil(9E/12)≥102 ordinary edges.

Two native checks give the upper bound. The first maximizes admissible outgoing sets on the 89 recorded twelve-vertex ordinary classes of size 135 and four of size 136. For size 135 the arc maxima are 47 on four classes and 48 on 85 classes. For size 136 each of the four classes admits precisely 48 as its maximum. The calculation checks every ordinary representative for tetrahedra and verifies the archived outgoing directions for each winner. Its exact upper-bound recursion made 38,054,601 calls.

The independent checker starts from all 40 eleven-vertex ordinary parents with 102 edges. It generates every dense extension by branching on missing link pairs and searches for compatible arcs by greedy-coloured clique branching. It examined 995,947 link-search nodes, 564 dense extensions and 10,103 clique nodes. It uses the elementary 55-arc upper bound for an eleven-vertex parent. Its upper bound therefore does not rely on the separate eleven-colour arc optimizations.

The finite input rosters and their lower-order extension certificates are under `../fourteen/`. `direction-results.json` and `independent.json` preserve precise commands, input and source hashes, stdout, stderr and exit status.
