# Enforcing all 23 triangle counts in a framed incidence matrix

After fixing a vertex v, put A=N(v) and let B contain its thirteen nonneighbors. The fixed A and B graphs and the domains of their cross-incidence rows and columns form a frame. Write x_i for the B-neighbor mask of i in A and y_b for the A-neighbor mask of b in B. The following conditions hold in every admissible completion.

For i in A, the triangles through i count the edges among v, its A-neighbors N_A(i), and its B-neighbors x_i. They give

    sum over j adjacent to i in A of |x_i intersect x_j|
      = 15 - degree_A(i) - edges_A(N_A(i)) - edges_B(x_i).

For b in B, the analogous edges have no contribution from v, and

    sum over d adjacent to b in B of |y_b intersect y_d|
      = 15 - edges_B(N_B(b)) - edges_A(y_b).

For each same-side edge the common neighbors on the opposite side form an independent set, since an edge there would make a four-clique. The total number of common neighbors belongs to 1 through 4 under the established neighborhood catalogues. For an A edge this includes v and all common A-neighbors. For a B edge it includes the common B-neighbors.

The checker fixes one candidate word and computes all attainable sums from the individual current neighbor domains using a 16-bit subset-sum calculation. A negative target or an unreachable fifteen-triangle target removes that candidate. It also requires every bit in each word to agree with an available bit in the corresponding opposite word. The process terminates since each strict change removes at least one word from a finite domain. A genuine solution remains after each change by substituting its actual neighbor words. The final domains may still admit incompatible assignments, so the existing incidence and physical checks follow on each surviving frame.

This filter accepts separate row and column domain arrays and returns the retained domains or false. For the marked single-edge driver set D.triangleGate=reduceTriangles. For a marked double-common-neighbor frame use frameSearchTwo(P,cornerIndex,reduceTriangles), where cornerIndex can be null.

As physical positive controls we enumerated all five-element symmetric step choices from 1 through 11 in the cyclic group of order 24, retaining 16 labeled cyclic graphs with the degree, triangle, edge-codegree and no-four-clique properties used by this filter. Every one of their singleton incidence assignments survives, as does the original word at every coordinate after adding distractors to the domains. All 960 single-edge deletions are detected. These controls test triangle propagation independently of the final independence-number condition. On the existing A44/B1843 control, 3,200, 3,364 and 520 frames satisfy the earlier sum-of-rows bound. All of them fail the per-vertex propagation before the first search node.
