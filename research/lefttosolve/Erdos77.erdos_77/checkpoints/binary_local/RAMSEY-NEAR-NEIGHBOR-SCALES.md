# Near adjacency rows and smaller asymmetric Ramsey numbers

Let G have no red clique of size k and no blue clique of size l. For a vertex v let C be its red neighbors whose adjacency rows disagree with the row of v on at most D coordinates outside both endpoints. For each integer s≥0 with s+2≤k, at least one of the following holds.

* The number of vertices in C is at most s(D+1).
* The red degree of v is at most (s+1)(D+1)+R(k−s−2,l)−1 when the residual Ramsey number is positive. With the Lean natural-subtraction convention the general residual summand is max(0,R(k−s−2,l)−1).

Each u in C misses at most D+1 vertices of the whole red neighborhood of v, counting u itself. Starting with an empty clique, a clique of j vertices in C rules out at most j(D+1) candidates. Thus if the first bound fails, we can choose s+1 mutually adjacent vertices of C. They form a clique of size s+2 together with v. After removing at most (s+1)(D+1) red neighbors of v, all remaining ones are common neighbors of that clique. Its common neighborhood avoids a red clique of size k−s−2 and a blue clique of size l. Complementing G gives the other color with its parameters exchanged.

The companion program enumerates all labeled graphs of order at most six. It obtains every needed residual Ramsey threshold up to order six directly from the same enumeration. For thresholds exceeding six, the test substitutes a smaller upper-bound summand; an exhaustive test of the stronger inequality at these small graph orders implies the reported comparison. On 33868 graphs, 2991785 vertex/radius/scale tests passed. In 153713 instances the degree alternative failed, leaving the close-neighbor alternative. In 722306 instances the close-neighbor alternative failed, leaving the degree bound. The first was forced and attained with positive close count in 8492 instances. The second was forced and attained strictly below the trivial n−1 ceiling in 17118 instances. Graph codes use bit i(i−1)/2+j for the edge {i,j}, i>j.

The inequality constrains actual profiles in a single large graph by an explicit family of smaller Ramsey numbers. It does not give a relation large enough to identify the limit of the diagonal Ramsey roots. The Lean development and its research checker are separate from the live upstream problem statement.

Reproduce the numerical census with `node row-degree-census.mjs`.
