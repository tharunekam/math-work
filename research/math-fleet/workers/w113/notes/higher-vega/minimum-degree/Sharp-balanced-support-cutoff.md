# Sharp weighted-degree threshold for extending a balanced five-cycle

Let H be triangle-free. Suppose a normalized weighting has positive support
inducing a complete blow-up of a five-cycle, with each of the five classes
of mass 1/5. If every row of H has weighted degree strictly greater than
3/10, then H admits a homomorphism to that five-cycle.

Every vertex sees at least two classes since a single class has mass 1/5.
It cannot see adjacent classes: any one neighbor in each would form a
triangle. Thus it sees exactly two classes, at distance two, and receives
their unique common-neighbor label on the five-cycle. If adjacent vertices
had nonadjacent or equal labels, their two class-neighborhoods would have
a common class C. Each misses less than 1/10 of the total mass in its two
classes. In particular their two neighborhoods overlap within C, of mass
1/5, producing a triangle. Every original edge therefore maps to a cycle edge.

The strict inequality is necessary. Replace class 0 of a balanced cycle
by two twins of mass 1/10 apiece. Keep the other four singleton classes
at 1/5. Adjoin two zero-weight vertices v and w and the edge vw. Join v to
the first twin and class 2; join w to the other twin and class 3. The
weighted degrees of v and w are 3/10; those of all six support vertices
are 2/5. There is no triangle. Every map of the original five-cycle
to itself restricts to an automorphism. The two twins then both map to 0.
Vertex v must map to 1 and vertex w to 4, contradicting their adjacency.

The eight-vertex example is isomorphic to the Wagner graph, the third
Andrásfai graph. The replay checks all 78,125 maps after a harmless target
rotation and records a literal isomorphism to the cyclic differences 3,4,5.
Run `python verify_balanced_cutoff.py`.
