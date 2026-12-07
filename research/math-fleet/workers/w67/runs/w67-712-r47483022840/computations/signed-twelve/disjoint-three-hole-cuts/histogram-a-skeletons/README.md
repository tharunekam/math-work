# Six-vertex skeletons for the remaining A histogram

This partial census concerns the E127/H3 twelve-point system with three disjoint holes, all signed degrees 31 and all signed pair codegrees at most six. Its histogram is two degree-three rows, four degree-four rows and six degree-five rows. Label the groups C={0,1}, Q={2,3,4,5}, P={6,7,8,9,10,11}.

For any vertex v, the incident fork count is C(d_v,2) plus two times its number of incoming C arcs, three times its number of incoming Q arcs and four times its number of incoming P arcs. It equals 22 on supported vertices and 24 on isolates.

Thus every vertex in Q has an even number of incoming Q arcs. The graph on Q cannot be blank, by the verified E127 blank-four-set exclusion. Among all 729 orientations with blanks on the six labelled Q pairs, exactly fifty are nonempty and have even indegree at every vertex.

For each of the nine distributions of three isolates across C, Q and P, the first generator examines all fifty Q graphs, all three C-pair directions and all 3^8 possibilities on the C-Q pairs. The required incoming and outgoing P counts are exact at each low vertex. The generator checks their integrality, nonnegativity, row capacities, the no-opposite capacity across the six P vertices and the internal P arc total. It quotients by every permutation preserving membership in C/Q and isolate status.

The second generator considers all 280 partitions of the nine supported vertices into three unlabelled triples. A hole cannot already contain a fork. Every fork-free four-set among the six low vertices needs a designated hole. For a low pair uv, its known fork contribution from the six low centres is exact. The remaining contribution is the number of common incoming P vertices. If their required incoming P counts are a,b, this lies between max(0,a+b−6) and min(a,b). The signed pair cap q≤6 requires at least four incident forks off a hole and two on a hole. The elementary limits are ten off a hole and nine on a hole. These filters preserve every completion.

Finally, permutations of the six P vertices preserving isolate status identify all full hole extensions with the same partition intersections on the six low vertices. Every supported P label is exchangeable before cross arcs are chosen, and isolated labels occur in no hole. The generated marked roster gives a representative for each retained low skeleton and hole-intersection pattern. Residual symmetry of a low skeleton may leave duplicate marked cases, which is harmless for exhaustive continuation.

The file receipt.json records the complete counts. The file marked.json lists every surviving marked low case. No full twelve-point exclusion follows from this partial enumeration.
