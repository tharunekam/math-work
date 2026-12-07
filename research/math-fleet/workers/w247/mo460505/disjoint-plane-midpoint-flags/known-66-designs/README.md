# Four published 66-point comparators and two further direction designs

**Independent literature and block-table check, 2026-12-07 UTC.** The six systems below are pairwise nonisomorphic. Each has 143 blocks on 66 points, and each of the 2,145 unordered point pairs belongs to exactly one block. Complete quadrilaterals distinguish all six.

| Table | Complete quadrilaterals | Source |
|---|---:|---|
| Zagreb record 1 | 53,053 | Krčadinac's order-13 catalogue |
| Zagreb record 2 | 52,884 | Same three-record catalogue |
| Zagreb record 3 | 53,729 | Same catalogue, also represented by Barker's Sage table |
| Banakh–Hetman–Ravsky | 51,680 | Example 3.1 |
| W247 alternating-group design | 52,032 | Immutable block table 5366b9b |
| W247 Klein-four design | 51,460 | Immutable block table 716ab56 |

A complete quadrilateral consists of four blocks with all six pairwise intersections present and distinct. To count, choose three indexed blocks in descending order with three distinct intersections. The fourth block must have smaller index, meet all three, and avoid all three mutual intersection points. This counts each four-block set once. The verifier uses this test after checking the design axioms.

## Published sources and independent comparisons

Krčadinac's Zagreb catalogue classifies the designs with an automorphism of order 13. It lists exactly three classes, all with full automorphism group of order 39, and gives all three quadrilateral counts. Denniston's original 1980 design belongs to this classification. The companion GAP file contains the actual 143 blocks in each record. All three table counts above were recomputed from those records. [Catalogue and references](https://web.math.pmf.unizg.hr/~krcko/results/steiner.html) · [Block data](https://web.math.pmf.unizg.hr/~krcko/results/steiner/2-66-6-1.des)

Banakh, Hetman and Ravsky give eleven base blocks and an acting group of order 20, isomorphic to the product of the cyclic groups of orders 2 and 10. Developing their blocks on orbits of sizes 20, 20, 20, 5 and 1 yields 143 distinct blocks and the fourth count above. [Example 3.1, arXiv:2507.16009v5](https://arxiv.org/html/2507.16009v5#S3)

Sage's separate database entry credits Colin Barker via Dan Gordon's La Jolla repository. The preserved Sage implementation develops eleven blocks by translation by 5 modulo 65, fixing point 65. Giovanni Acerbi's covering index also credits its 143-block record to Barker via Gordon and dates it to 14 November 2008. [Sage documentation](https://doc.sagemath.org/html/en/reference/combinat/sage/combinat/designs/database.html#sage.combinat.designs.database.BIBD_66_6_1) · [Immutable implementation](https://github.com/sagemath/sage/blob/8c9249af83a5625d04deba682e7771ba2937b55c/src/sage/combinat/designs/database.py) · [Acerbi table](https://www.coveringrepository.com/systems.aspx?k=6) · [Gordon's archived repository](https://doi.org/10.5281/zenodo.24119701)

Here is an explicit isomorphism from Barker to Zagreb record 3. Subtract one from Zagreb's published point labels. Send Barker point 65 to 0. For the remaining points write `x = 5q + r`, with `0 ≤ r < 5`, and set

```
f(x) = 1 + 13π(r) + (4q mod 13)
π(0),…,π(4) = 2, 4, 3, 1, 0.
```

The verification checks that the 66 images are distinct and that the images of all 143 Barker blocks belong to Zagreb record 3. The two block sets therefore agree exactly after relabelling.

The W247 inputs are the original [alternating-group block table](https://github.com/tharunekam/math-work/blob/5366b9b666e8815e1d928aafb95e41ac335fb44e/research/math-fleet/workers/w247/mo460505/new-direction-designs/direction-design-1.json) and [Klein-four block table](https://github.com/tharunekam/math-work/blob/716ab566413798d740b4ed23d75e708379764ec8/research/math-fleet/workers/w247/mo460505/new-direction-designs/klein-four-design.json). Their full-group calculations are recorded in the construction work. Distinguishing the six classes here requires only the point-pair and quadrilateral checks.

## Scope of the literature search

The search covered the two parameter orders `S(2,6,66)` and `2-(66,6,1)`, the BIBD and covering notation, authors and references in the Zagreb and BHR sources, the group names and the two new numerical fingerprints. The later Erdős–Ko–Rado literature studies 66-point systems with tight dual arcs. The recent 23-system construction by Kiermaier and coauthors has 91 points. The six-class conclusion follows directly from the above tables. An unrestricted classification or global priority claim would require additional evidence. [Erdős–Ko–Rado paper](https://arxiv.org/abs/2609.26607) · [91-point paper](https://doi.org/10.1007/s10801-025-01468-6)

Run `node check-six-designs.mjs` with Node 18 or later. An optional directory argument reads the four source files from disk using the filenames in the script. The two published orbit constructions, the six distinct counts, and the Barker isomorphism can all be checked with standard Node and the cited input data.
