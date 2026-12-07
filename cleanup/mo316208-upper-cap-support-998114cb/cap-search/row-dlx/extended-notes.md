# Four additional primitive families in the row exact cover

The extended runner preserves every row ID in the frozen triple/quartet catalogue. It appends integer-midpoint rows of length five and six obtained from the four scale-primitive, indecomposable motifs of those lengths in the radius-twelve census. Each row may be translated, reversed and scaled by any nonzero integer that fits the free slots. The underlying physical core, unique forward odd quartet, degree equalities, acyclicity checker and entire positive replay route are unchanged.

| Primitive signed halfspans | Degree | C90 original-core placements |
|---|---:|---:|
| 1, −2, −4, −6, −12 | 5 | 122 |
| 1, −2, −3, −4, 12 | 5 | 125 |
| 2, −3, −4, 6, −12 | 5 | 119 |
| 1, −2, −3, −4, 6, −12 | 6 | 118 |

At center p and signed scale k, a halfspan j represents the arc p−kj→p+kj. The anchor with the smallest absolute halfspan recovers the center and signed scale. Gcd one and distinct canonical signed halfspan patterns prevent aliases between families. A second check rejects duplicate full row edge sets. Every inserted row is tested by exact fractional arithmetic and for compatibility with the existing chain components. At an integer midpoint the original modular support filter cannot remove an arc of one of these neutral and internally compatible rows. Its arcs themselves form a zero residue choice at every modulus, selecting no reversed pair. The independent width-90 control also enumerates every center/scale directly against the propagated arc set and agrees on all 484 additions.

The source catalogue proves there is no proper neutral subset of any added signed row. Dilation and reversal preserve this property. Thus a five- or six-edge row cannot be represented by a union of smaller disjoint neutral rows using its exact arcs at the same midpoint. A global cap may admit alternative coverage or other row decompositions. The search covers the specified four families and the frozen catalogue only.

For a complete solution at width C, the earlier C→C+8 padding construction retains eligibility within this extended family. The added Q packet consists of two legal neutral four-edge rows, both admitted in the frozen catalogue. The fixed low bridges, sink and old residual rows persist. This one-way implication relies on the established Q frontier and on the width and fixed core being admissible at both cuts. Removing a Q packet from an arbitrary solution at the larger width additionally requires that its eight edges be present and that the rest still have an allowed row partition. No smaller-width exclusion can be transported to a larger width. No symmetry-breaking or width cutoff was added here.

The original C90 profile contains 651 even triples, 2089 even quartets and 67 odd quartets. Its first 2807 native input rows are byte-for-byte identical in the extended packet. The combined C90 packet has 3291 rows. Each added family records a start/end row ID, signed-scale counts, and its primitive shape in the model receipt. C90 here means original core, translation 0 and sink 10.

Commands from the workspace root:

```sh
python cap-search/row-dlx/extended.py 90 0 10 --build-only --out cap-search/row-dlx/controls/extended-C90
python cap-search/row-dlx/check_extended.py
```

To run the candidate finder, omit `--build-only` and choose a separate output prefix. The frozen rollback-DLX binary accepts the larger rows without alteration. The control uses real rationally neutral rows of degrees 4, 5 and 6 to complete a synthetic five-path exact cover. It checks the returned IDs and all physical-row slot equalities, runs the original candidate writer, and confirms the actual cap gate rejects the synthetic fixture. Full numerical 48-path replay requires a real cap with an archived upper wiring; none is asserted by the control.
