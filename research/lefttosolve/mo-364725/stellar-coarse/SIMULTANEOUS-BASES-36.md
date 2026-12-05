# Simultaneous bases through rank 36

Let `A` be the physical signed triangle-by-tetrahedron boundary matrix of any finite simplicial complex. Suppose its ranks over the rationals, F2 and F3 are all `r`. If `r ≤ 36`, the matrix has a single set of `r` columns independent over both finite fields. An integral-acyclic complex satisfies the rank hypothesis since the image equals the kernel of the next boundary and that kernel is a primitive sublattice of the triangle chains. A common two-field basis is a necessary condition for a unit minor. The previously established physical-unit theorem for codimension four reaches deficit 24.

## An exchange test

Choose a binary basis B of columns that maximizes its ternary rank. Suppose it fails to have full ternary rank, and let T be the union of the supports of all ternary dependencies within B. Its complement S in B consists of ternary coloops. Take an actual column c outside the ternary span of B, using the rank hypothesis. Write c over F2 as the sum of the unique set U of basis columns.

If U intersects T at e, replacing e by c preserves binary independence, and raises the ternary rank because deleting e preserves the old ternary span. Thus U is contained in S. The set U∪{c} is ternary independent and its sum over F2 is zero. The census below gives |U|≥14.

A nonzero ternary dependency has a closed support since a triangle in exactly one participating tetrahedron would have nonzero coefficient in its boundary. Its support is binary independent since it lies inside B. The sharp closed-core enumeration in FIRST-CLOSED-CORES.md puts its size at ≥23. Therefore |B|≥|T|+|U|≥23+14=37, a contradiction.

## Smallest binary-even, ternary-independent support

In a nonempty globally smallest such family, every occupied vertex v lies on at least six tetrahedra. Its link is a nonzero binary 2-cycle. Choose one link triangle abc. Cancellation of its three edges requires at least three distinct additional triangles. At four triangles the three additional ones have the forms abx, bcy, caz. The two noncentral edges on each must cancel, forcing x=y=z. Five triangles have odd total edge incidence and cannot constitute a binary cycle.

If the link of v is this four-triangle tetrahedron boundary on a,b,c,d, replace its four cones from v by abcd. The old family did not already contain abcd because all five tetrahedra form a signed integral cycle. The replacement preserves the binary sum. Each ternary relation among the replacement family lifts to one among the original since the boundary of abcd is a signed sum of the four removed boundaries. A nonzero coefficient at abcd lifts to four nonzero coefficients on the removed columns. Therefore the new family is smaller, nonempty and still ternary independent. This rules out degree four.

Double counting tetrahedron-vertex incidences gives at most floor(4L/6) vertices for a least family of L tetrahedra. The exact search starts from an arbitrarily relabeled tetrahedron 0123. Each odd triangle must receive an extra coface. The algorithm chooses the odd triangle with the fewest candidates. It tries its existing-label choices and one representative for the choice of a new vertex, using earlier siblings as exclusions to enumerate each extension according to its earliest chosen coface. These exclusions concern already labeled vertices because the fresh-vertex choice is last. It maintains the actual alternating signed boundaries by exact F3 elimination. An inserted ternary dependence, more than four outstanding odd triangles per remaining tetrahedron, or more than four required remaining vertex incidences per remaining tetrahedron rules out a branch. An even proper prefix of a putative globally smallest witness would already be a smaller ternary-independent even family, so descent stops at every even prefix.

The executable at `bb4fa0ccba6d6fdc9545b33c46e553a744612a1e` is `least_ternary_independent_cycle.py`. Exact replay produces:

```console
$ python3 least_ternary_independent_cycle.py 9 14
{"ambient": 9, "cap": 14, "visits": 14917, "dependent": 348, "even": 0, "one": null}
$ python3 least_ternary_independent_cycle.py 10 15
{"ambient": 10, "cap": 15, "visits": 64646, "dependent": 1223, "even": 18, "one": [15, 23, 27, 45, 53, 89, 105, 113, 78, 86, 58, 106, 114, 60, 92]}
```

Bit i of each listed integer denotes vertex i. The printed size-15 example establishes sharpness of the cycle bound. Counts are the terminal presentations for this explicitly rooted search and may represent isomorphic complexes. This exact computation uses ordinary Python and has not been formalized in Lean.
