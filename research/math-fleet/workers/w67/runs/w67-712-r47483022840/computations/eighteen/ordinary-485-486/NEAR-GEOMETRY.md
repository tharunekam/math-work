# Sharp arc assignments on all 485-edge representatives of order eighteen

The 823 ordinary isomorphism representatives split into 780 with maximum 108 arcs and 43 with maximum 107. On the fixed representatives there are precisely 32,891 assignments of 108 arcs. The count is before quotienting by automorphisms. The partition below applies independently of the vertex weights.

| Blank components | Induced directed four-cycles | Ordinary triples in the complemented Fon-der-Flaass family | Assignments |
| --- | --- | --- | ---: |
| Complete cliques | Absent | All | 14,464 |
| Complete cliques | Present | All | 254 |
| Some component incomplete | Absent | Some outside | 17,932 |
| Some component incomplete | Present | Some outside | 241 |

For every one of the 14,464 assignments on the first line, the ordinary hypergraph is contained in the complement of the Fon-der-Flaass family of a complete multipartite orientation without an induced directed four-cycle. The repeated-colour triples agree with this complement under blow-up, as proved in GEOMETRY.md. Razborov's theorem therefore gives an upper bound of 5/9 for arbitrary nonnegative weights. There are 752 ordinary representatives admitting at least one such assignment, and 484 on which every 108-arc assignment has this certificate. This argument gives no arbitrary-weight conclusion for the other assignments. The one-exceptional-weight result in GEOMETRY.md is independent.

Compile all-optimal-arcs.c with a C compiler and run it with arguments 18 and 108, redirecting the 823 binary ordinary words to its standard input. The run visits 3,906,663 nodes. For each colour the search computes maximal independent sets of its ordinary vertex link. When two preferred rows contain opposite arcs the disjoint branches forbid the first arc or require it and remove incompatible arcs. In a conflict-free leaf the chosen assignment is emitted and alternatives are partitioned by their first different free arc. The previously established 109-arc exclusion ensures that every emitted row tuple has exactly 108 arcs. geometry485.cjs checks the resulting compressed tuples against the independent triple and induced-cycle predicates in verify.cjs. The input words can be reconstructed by the unpack function of verify.cjs from catalog485.gz in its published order.
