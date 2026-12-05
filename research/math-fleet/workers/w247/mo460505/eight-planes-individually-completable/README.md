# Eight signed planes with every triangle separately completable

On 133 labelled points there is a partial Steiner triple system with 406 lines, nine complete rooted planes and eight complete external planes. The eight external planes give all endpoint choices of the same three noncoplanar directions 1, 2 and 3. Of the 383,306 three-point subsets, 406 are already lines. **Each of the other 382,900 triples can individually be made to generate a Steiner plane of order thirteen, using points of this same 133-point set, while retaining every one of the 406 assigned lines and maintaining uniqueness of the line through a pair.** This is a separate extension for each triple. A simultaneous completion to a full linear space remains open.

The only thirteen-point hulls in the common table are the seventeen listed complete planes. No triple generates more than thirteen points. The 406 lines cover 1,218 of the 8,778 point pairs. The six directions of each of the nine rooted planes are forced by the eight external systems and the 66 lines through the root. The nine local Steiner fillings were reselected. Their old fillings in the 109-block packet already generate fourteen-point obstructions when taken together.

## Full finite census

| Present hull size | Three-point subsets |
|---:|---:|
| 3 | 260,269 |
| 4 | 72,849 |
| 5 | 32,024 |
| 6 | 4,688 |
| 7 | 5,398 |
| 8 | 1,016 |
| 9 | 1,444 |
| 10 | 372 |
| 11 | 601 |
| 12 | 225 |
| 13 | 4,420 |
| 14 or larger | 0 |

For each seed, the verifier repeatedly completes covered pairs in the displayed physical table. It then embeds the entire generated partial line system into an abstract STS(13). Images of the seed determine images of all generated points, so trying the ordered noncollinear seed images in two fixed Steiner systems is exhaustive. A line already assigned on the hull must be preserved by the embedding. Seeds of size three with no assigned internal line can be sent to any noncollinear target triple.

To realize the missing target points on actual ambient labels, the verifier constructs two independent sets. For an external hull it selects enough extra points that no pair among them or between them and the hull is already assigned. It can then transfer the remaining abstract plane points to those labels in any order. For a hull through the root it selects enough new rays whose pairs of directions, with each other and the current rays, have no assigned cross-ray physical pair. In the abstract Steiner plane the unused points already form pairs through the image of the root, since every existing ray in the hull has both endpoints. Map those unused pairs to the new ambient rays. All existing vertical lines are preserved. In either case there is no conflicting assigned pair, so adjoining the abstract plane's lines gives the claimed individual extension. Any noncollinear triple in an STS(13) generates the whole plane: a proper noncollinear Steiner subsystem would have at least seven points, and a subsystem of size k with one exterior point requires k further exterior points.

Run `node verify.mjs` in this directory. The verifier checks pair uniqueness, the seventeen displayed Steiner systems, all eight endpoint choices, every generated hull and the availability of actual fresh points or rays for each required extension. receipt.json records the full output, including the fixed independent sets used. Original physical line labels and old-chart obstruction certificates are documented in ../eight-endpoint-rooted-109/ and ../fixed-table-obstructions/.

A simultaneous extension of these exact fillings is excluded by the two explicit triangle hulls in two-triangle-obstruction.md. The two seeds share a forced plane containing at least sixteen distinct points.
