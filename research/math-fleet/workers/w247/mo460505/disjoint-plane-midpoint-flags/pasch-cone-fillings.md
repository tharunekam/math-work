# Filling an external Pasch

Four planes through one root can share six distinct root lines. An endpoint choice on each of the six lines gives a Pasch in a fifth plane whenever all four chosen stars are physical lines. The [quadrangle-signing rule](quadrangle-signings.md) tests the shared endpoints. This calculation also fills the private points of all prescribed planes, and tests what their products force on every remaining triple.

## Marked local planes

Mark a root and an ordered line missing it. Its three opposite endpoints are determined by the root products. Complete the labeling by repeatedly taking products of assigned points in a fixed order. The resulting labeled multiplication table is a complete invariant of the marked plane: its anchors generate the entire local system, and the labeling is equivariant. Marking the ordered four lines of a Pasch likewise labels its six pairwise intersections and then its whole plane. The exact numbers of inequivalent root and Pasch fillings are respectively 40 and 8 for the cyclic system, 260 and 32 for the noncyclic system.

The [constructor](pasch-cone-fillings.cjs) builds the cyclic model by developing \(\{0,1,4\}\) and \(\{0,2,7\}\) in \(\mathbb Z/13\), and obtains the other isomorphism type by a Pasch trade. For its three examples, every prescribed plane itself uses the cyclic model. The six ray labels are in lexicographic edge order on four vertices. With a single full signing the four rooted planes and its external Pasch plane use 44 points. With two full signings changing a four-cycle of rays, the two exterior planes share the line on the two unchanged points, including its third point. With a triangle change the three unchanged points are already the common line. All other private points are kept distinct.

| Changed edges for second signing | Points | Planes | Distinct lines | Exterior triples | Largest forced exterior hull |
|---|---:|---:|---:|---:|---:|
| Only one full signing | 44 | 5 | 120 | 11,824 | 6 |
| Four-cycle | 50 | 6 | 141 | 17,899 | 7 |
| Triangle | 51 | 6 | 142 | 19,123 | 7 |

Exterior triples here are triples contained in none of the prescribed planes. Take closure under every known product. No resulting hull meets a prescribed plane in three noncollinear or four arbitrary points. Two maximal exterior hulls share no triple on which a further common plane is forced. Every maximal exterior hull individually admits an injective line-preserving map into either model of STS(13), checked by enumerating injections subject to its prescribed products. A length-three intersection can still have an as-yet unspecified product. Thus these are partial systems passing the stated closure and embedding tests; simultaneous completion to 133 points remains open. The [full output](pasch-cone-fillings.json) includes all hull-size distributions and maximal section counts.
