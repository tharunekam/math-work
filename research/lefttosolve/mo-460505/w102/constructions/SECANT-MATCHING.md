# Four-dimensional weighted cap sections: sharper secant-matching obstruction

Scope: all regular elementary-abelian translation models with (v,k,m)=(2187,3,27), as in CAP-SECTIONS.md and WEIGHTED-CAP-SECTIONS.md. Independent of the Bose embeddings and reserved case intervals. No claim about the unrestricted root.

**Result.** Every four-dimensional vector subspace U has weight W(U) <= 38 (previously 39); if U contains a vector host, W(U) <= 37. The third generalized Hamming weight is consequently at least 70 (previously 69); the common kernel has dimension four.

Proof: use a,b,c,d for the number of hosts meeting U in dimensions 3,2,1,0. A host contains exactly four short projective directions, forming a quadrangle; every nonshort lies in exactly one host. In dimension four a<=1. Write n for the number of shorts of U and y for the number of b intersections with exactly two shorts. The earlier incidence equations yield
    3W=13a+4b+c-40,
    y >= max(0,3W+n-4a-b-c),
    0<=y<=b, y+6a<=n(n-1)/2, W<=12n,
    a+b+c+d=109.
For each crossing host counted by y, its projective intersection line contains precisely two short points x,y and the other two projective points represented by x+y,x-y. These two complementary points are nonshort and cannot appear in another host. Hence the selected secants correspond to a matching in a graph whose vertices are nonshort points and whose edges join the two complementary points on each secant of the short cap. If a=1, a crossing intersection line must meet the contained host in exactly one point. That point must be short, and if the line has two shorts precisely one belongs to the contained host's quadrangle. Thus restrict the graph to cross pairs between that quadrangle and shorts outside it. The matching bound strengthens the previous pair-count relaxation.

Exact normalizations: for a=0 and a spanning cap, take four independent cap points to projective basis vectors 1,3,9,27 (little-endian ternary labels). All normalized caps arise by adjoining subsets of the other 36 directions and rejecting any triple on a line. Nonspanning caps have n<=4 and the trivial binomial bound suffices. For a=1, take the four shorts of the contained host to 1,3,9,13. If n>4 take one exterior cap point to 27, which is independent of the host. For n=4 there are zero cross secants. The normalizations only require invertible linear transformations, preserving incidence. The following exact census does not assume the published maximum cap size in PG(3,3): no normalized cap has size >10 (the search does not impose that cap).

| n | a=0 normalized caps | a=0 maximum matching | a=1 normalized caps | a=1 maximum matching |
|---|---:|---:|---:|---:|
|4|1|6|1 (quadrangle only)|0|
|5|24|10|1|4|
|6|204|10|18|6|
|7|712|10|96|7|
|8|890|12|160|8|
|9|144|12|30|8|
|10|24|15|6|8|

An independent standard Python/NetworkX enumeration (incremental forbidden sets and Edmonds matching) and the separate JavaScript replay (direct triple tests and exact recursive matching on bit masks) gave identical counts and maxima for both spanning normalizations. The JavaScript replay also checks all integer tuples above, taking y at its necessary lower bound, and gives W maxima 38 (a=0) and 37 (a=1). The only tuples at 38 are (a,b,c,n,lower_y)=(0,15,94,5,10) and (0,15,94,10,15). At 37 with a=1 the five tuples are (1,10,98,n,n-1) for n=5..9. In every extremal case d=0. These tuples are relaxation outcomes, not claimed attainable.

Reproduce: node secant-matching.mjs. Executed independent replay source at 0e422d412326882a04904e45c08753d5324476ca; readback identical. The generalized Hamming weight improvement is d_3>=70; for every three independent code functionals whose four-dimensional common kernel contains a host, the support size is at least 71. All other previous generalized bounds remain unchanged.
