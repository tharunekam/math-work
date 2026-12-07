# Marked faces and the unrestricted limiting problem

Let r≥3 and k>r. Fix a set S of r−1 marked vertices, put m=n−r+1, and prescribe any c with 0≤c≤m. Write P(n,c) for the maximum number of edges in a k-clique-free r-uniform family with exactly c extensions of S. If M(n) denotes the ordinary extremal number, then

    M(m)+c ≤ P(n,c) ≤ M(n).

For the lower inequality take an extremal family on the m old vertices and add the c edges S∪{v} for v in an arbitrary c-set of old vertices. A k-set K entirely in the old vertices is already admissible. If K meets S, it contains both a marked vertex and at least two old vertices because k exceeds r and |S|=r−1. Pick a marked vertex and two distinct old vertices of K and extend these to an r-subset of K; this uses r≥3. This r-subset meets S and has at least two old vertices. It belongs to neither part of the construction. Thus the enlarged family is admissible and has exactly the required codegree.

Consequently every varying prescription c(n) has the same limiting normalized maximum as the unrestricted problem. With M extended by zero at orders below r, no regularity in c(n) is needed. Indeed M(n)−M(m)≤choose(n,r)−choose(m,r) by restricting any extremizer to a specified m-set. The right side is at most (r−1)choose(n−1,r−1) by counting edges meeting one of the marked vertices. For n≥r the normalized gap between M(n) and P(n,c) is at most r(r−1)/n, uniformly in c. This relationship supplies no value for the unknown common limit.

For k=r+1, every pair {v,w} of marked neighbours forces a missing r-edge in S∪{v,w}. The extensions S∪{v} and S∪{w} are present. The missing edge consists of both v,w and r−2 members of S. Hence distinct neighbour pairs force distinct missing edges. Combined with the m−c absent marked extensions and the ordinary deficits among the m old vertices, the disjoint missing strata give

    P(n,c) ≤ M(m) + choose(n,r) − choose(m,r) − (m−c) − choose(c,2).

For r=3 this simplifies to M(m)+2choose(m,2)+c−choose(c,2). When c=m, a 2-colouring of the pairs of an extremal m-vertex family without a monochromatic old triple attains M(m)+choose(m,2)+m. Put one old-pair edge through the root indicated by its colour and put all m pair extensions through both roots.

For the cyclic three-part construction use cross colours 0,1,0 on the cyclic pairs A→B, B→C, C→A and use the opposite colour on each within-part pair relative to that part's outgoing cross colour. An ordinary triple has one point in each part or has two points in a part and one in its cyclic successor. In both cases its three pairs see both colours. Balanced cyclic old families attain the ordinary maximum of 405 on 17 and 486 on 18. Thus the full marked-pair extrema on 19 and 20 vertices are 558 and 657. The replay checks all 3,876 and 4,845 four-sets, respectively.
