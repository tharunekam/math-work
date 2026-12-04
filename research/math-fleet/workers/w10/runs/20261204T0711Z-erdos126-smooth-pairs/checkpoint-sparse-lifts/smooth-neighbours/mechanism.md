# Smooth complementary partitions and four-anchor extensions

For a bound y, call a positive integer smooth if each prime factor is at most y. A positive rational is an S-unit here when its reduced numerator and denominator are both smooth. The goal in Erdős 126 is asymptotic. The following finite constructions and sufficient criterion do not establish that asymptotic.

## Four vertices from three partitions

Write the same positive integer W as A_i+B_i in three ways, with all six summands smooth. Put d_i=A_i−B_i. For one fixed sign product η∈{−1,1}, take the four candidates

    z_s=W+s_1 d_1+s_2 d_2+s_3 d_3,        s_1 s_2 s_3=η.

Two different sign vectors with that product agree in exactly one place j. Their two candidates consequently have sum 2W+2s_j d_j, equal to 4A_j or 4B_j. If the four candidates are distinct and positive, they yield a positive integral clique. Dividing all by their gcd preserves smoothness. The vertices themselves need have no restricted prime support. Conversely, for any four distinct positive vertices, each partition of the total W into two opposite edge sums is a pair of positive smooth numbers if the clique is smooth. Taking three edge sums incident to a fixed vertex as the three A_i reconstructs four times the original vertices using the formula. We use the forward direction with a restricted computational catalogue.

For a primitive four-vertex seed B and an integer limit H, compute

    C={x:1≤x≤H, x∉B, and x+b is smooth for every b∈B}.

Let m=|C| and let e count pairs of distinct members of C with a nonsmooth sum. There are at least m²/(m+2e) mutually compatible extensions when m>0. Indeed, take a uniformly random vertex ordering in the graph of forbidden pairs and retain vertices coming before every neighbor. They are independent, and their expected number is the sum of 1/(1+degree). Cauchy–Schwarz gives the bound. The same argument permits an additional palette T of primes: count a pair as forbidden only if its sum has a prime factor outside the base primes and T. The four-vertex anchor and its individual extension conditions have already been verified.

**Unresolved arithmetic criterion.** It would suffice, at every sufficiently large dyadic y, to find three complementary smooth partitions of some W (or any other smooth four-seed), a finite extension set C, and optionally |T|=O(y/log y) extra primes, for which m/y tends to infinity and e=o(m²/y). Then the resulting integer clique has size N_y with N_y/y tending to infinity while using O(y/log y) primes. To pass to all n, fix a large integer h and take the dyadic y between n/(2h) and n/h. For all sufficiently large n we have N_y≥2hy≥n; take n vertices. The prime count divided by n/log n is O(1/h). Let h tend to infinity. This criterion expresses the remaining issue through common smooth translates and collisions between those translates. The known primitive-height inequality requires successful configurations to have superpolynomial primitive prime powers in their full collection. The finite tests below provide no asymptotic estimate for e.

## Exact finite experiment

For y=19,29,37 we enumerate prime powers W≤10^10 with prime base at most y. For each W consider all primitive decompositions W=A+B with y³<B<A≤4B and both summands smooth. Candidate generation in balanced.cpp enumerates all bounded smooth integers and checks A=W−B directly. Both choices of sign product and all triples of distinct decompositions were tested. We retain distinct positive primitive four-sets. For every retained four-set we enumerate exactly the admissible 1≤x≤100,000 by visiting every smooth x+min(B) in that interval and testing all three other translates. The local extension graph is small enough to enumerate the exact maximum using an elementary non-repeating subset search. The complete finite counts follow.

| y | Distinct positive four-seeds | Seeds with extra vertices | Seed/extra incidences | Largest extra neighborhood | Largest total with cutoff |
|---|---:|---:|---:|---:|---:|
| 19 | 4 | 3 | 7 | 3 | 7 |
| 29 | 206 | 150 | 418 | 14 | 7 |
| 37 | 3,949 | 1,862 | 4,196 | 14 | 8 |

One y=37 witness is {3003,5775,15015,51909,88881,89089,96096,99561}, from W=279841. One y=19 witness is {4300,4436,5900,8500,9725,11884,23000}, from W=28561. The separate collect.py replay explicitly factors all pair sums of every exported maximum witness. For the seven-point witness one primitive pair sum contains 19^3. The data do not improve the interval's asymptotic result.

A second replay considers every subset of each finite extension neighborhood and counts all distinct new primes needed between its vertices. Four-seeds without extensions are immaterial to maxima. With the base y=37, one additional prime 43 permits nine positive vertices, and four additional primes 43,67,229,1319 permit ten. All 76,906 subsets of nonempty neighborhoods at y=37 were checked. Corresponding y=19 and y=29 subset totals are 16 and 23,498. The full sets and exact realized prime supports are in palette-check.json.

## Sparse positive S-unit neighbors

Separately, coprime smooth U,V,U+V give two admissible orientations, U/V and V/U, each forming smooth pair sums with 1 after a common smooth scaling. For two seeds, same orientation requires U_i V_j+U_j V_i smooth. Opposite orientation requires U_i U_j+V_i V_j smooth. A prescribed subset of base ratios therefore works if every pair has at least one allowed orientation and the parity constraints from pairs with exactly one allowed orientation are consistent around every cycle. This condition can be tested by propagating binary signs. Any concrete oriented clique can be cleared to positive integers using the lcm of its smooth denominators.

The tall catalogue has U>y³, V≤y, U+V≤10^10, giving 19,105,427,1453 base ratios for y=13,19,29,37. The balanced prime-power-total catalogue supplied an additional 6,17,77,227 ratios with both summands above y³. The combined exact maxima including vertex 1 were 3,4,5,6, respectively. The balanced addition yielded opposite-orientation edges, including 13 such pairs at y=37. Using the same tall input family with variable positive anchor shift t=(u−1)/2 for 14 prescribed smooth values of u gave maxima 4,5,5,6 across those y values. Here the two anchors are t,t+1, and a large base ratio r produces r−t if positive. The remaining pair numerator is U_i V_j+U_j V_i−(u−1)V_i V_j. All reported integer witnesses were checked after clearing denominators. These finite orientations complement the nonunit-vertex four-partition construction.

## A prime-labelled selection bound

There is also a sufficient test that allows many forbidden edges to carry the same unwanted prime. On C and with y≥2, retain only pairs whose sums have no prime factor p outside the allowed set of primes ≤y together with T. For each such unwanted p actually dividing some pair sum, partition C by residues modulo p. For every two nonempty opposite nonzero classes independently choose one whole class with equal probability and discard its opposite. A class with no opposite suffers no deletion. In the zero class, if it has z_p>1 members, uniformly retain just one. All choices across primes and residue orbits are independent. Every surviving pair has allowed sum. A vertex x has retention probability

    2^(−b(x)) · product over p|x with z_p>1 of 1/z_p,

where b(x) counts unwanted prime divisors of some x+x' with p not dividing x and x' distinct from x in C. Thus four plus the sum of these probabilities is a lower bound for a realizable clique size. Fixing each choice in turn to maximize conditional expectation makes the construction deterministic. This applies the earlier signed-residue idea to omitted primes, directly producing an admissible subset. A superlinear sum of retention probabilities relative to y at every large dyadic y would give the full little-o result as above, even in the presence of dense forbidden bipartite pieces. The strongest base-palette certificate in the y=37 sample has expected extension count 25/8 and realizes four extensions. With two frequency-selected additional primes, a certificate of 17/4 realizes five extensions.
