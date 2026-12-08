# An involution preserving all five points of the empty-fiber block

There is a one-factorization of the complete graph on 14 vertices, a puncture at two vertices, and a Steiner triple system on the 13 colors for which an involution survives on all five exterior points of the empty-fiber block. The resulting block traces on 30 points cover each pair once and have size at most six. This gives a local realization of the order-two possibility in the [marked stabilizer bound](fixed-points-at-deficit-two.md). Extending this incidence structure to a Steiner 2-(66,6,1) design remains open.

## The colored graph and the section

Use the 13 matchings in [the certificate](involutory-gluing.json) and let the vertex involution exchange 0 with 1, 2 with 3, and so on through 12 with 13. The induced color permutation has cycles

    (0 4)(1 11)(2 6)(7 12)(8 9), with 3, 5, 10 fixed.

The three fixed matchings contain respectively one, one and five of the seven vertex pairs interchanged by the involution. Each exchanged pair of matchings contains none. The 26 triples listed in the certificate form a Steiner triple system on the colors. The displayed permutation preserves these triples. Four triples form a Pasch configuration when their six points each occur twice. This section has eight such configurations.

Delete vertices 2 and 3, and call the twelve survivors H. Use the 13 colors as a disjoint point set S. For each edge of matching s, retain a block label containing s and the surviving endpoints of that edge. These 91 labels and the 26 section triples cover each pair of S ∪ H exactly once. The unique empty fiber occurs at the former edge {2,3} of matching 10. Its label E initially contains just color 10.

## Five points on the same block

Give the five new points the names y0 through y4. In the certificate, bit 7s+j stands for edge j in matching s (all indices start at zero), while bit 91+i stands for section triple i. Each hexadecimal mask lists the labels for one new point, with E understood to be present in all five rows. The labels in each row meet the 25 old points exactly once. The only label common to any two rows is E. Consequently every old–new pair and each pair among the five new points occurs exactly once. The largest resulting block has size six, reached by E.

Point y0 lies on two section triples. Each of y1 through y4 lies on one section triple. These are the ordinary and the four exceptional points required on E by the [deficit-two incidence equations](section-deficit-two.md). The involution of S ∪ H carries the five rows to y0, y2, y1, y4 and y3 in that order. This proves the claimed order-two action on the 30 points.

## Distinguishing the puncture

On both the full graph and the graph induced on H the entire group of vertex permutations that permute the edge colors has order two. To enumerate it, assign the images of the vertices in order. Each pair of assigned vertices prescribes one color image. Prune the branch whenever a color would acquire two images or two colors would acquire the same image. A full assignment is precisely a color-permuting automorphism, because all 13 colors occur in each graph. Only the identity and the indicated involution survive in either graph.

Every one of the fourteen [previously audited tables](fixed-points-at-deficit-two.md) admits an order-thirteen symmetry before puncturing. Their punctures either have no involution or have only involutions fixing one color. Thus neither the full colored graph nor its puncture here is isomorphic, even up to renaming colors, to the corresponding members of that family. The three fixed colors are essential to matching this involution with the marked Steiner section.

Run the following command from this directory to verify the incidence, Pasch count and exhaustive automorphism computation.

```sh
python -I check_symmetric_gluing.py involutory-gluing.json
```
