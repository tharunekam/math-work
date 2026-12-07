# Ninety-nine rooted planes in a complete order-eleven table

The file `nine-spreads-99-planes.json` gives all 266 base triples of a complete ordinary STS(133). It contains 99 specifically prescribed closed STS(13) planes, comprising nine size-eleven orbits through the fixed point. Each of the nine orbits partitions the 132 nonroot points into its eleven twelve-point complements.

Choose ray i·k in each of six direction layers i=0,…,5, with indices taken modulo eleven. Develop each resulting six-ray block under simultaneous translation. We used slope k=0,…,8. Two rays from different layers are shared by at most one of these blocks. On every block choose one of the two complete STS(13) tables with its root and six rays identified. Prescribe the remaining triples by a positive orbital triangle cover of the residual pair columns. The complete base table is provided independently of the search path.

Developing the 266 triples gives all 2,926 lines on 133 points, all 8,778 pairs once. No triple consists of three points from one of the twelve physical point orbits. An exhaustive computation of all 383,306 three-point hulls gives

| Hull order | Number of triples |
| --- | ---: |
| 3 | 2,926 |
| 13 | 25,740 |
| 133 | 354,640 |

All 99 thirteen-point planes are precisely the prescribed root planes; the other noncollinear triples generate the entire configuration. This verifies actual simultaneous gluing of nine transverse local plane orbits at the ambient order. It does not solve the 133-point, 13-generated-plane problem. Indeed our previously checked residual pencil bound already precludes three of these spread orbits in a solution with the order-eleven action.

For these proportional spreads, ten is a genuine obstruction even to completing the ordinary Steiner table. If ten of the eleven slopes of the transversal design are present, a ray from one layer is adjacent to exactly one unused ray of each other layer. Hence a remaining physical triangle containing two points from distinct rays of the same direction layer cannot use a point in another layer. The same assertion holds for eleven filled slopes by exhaustion of all interlayer pairs. Each 22-point direction layer has exactly 220 remaining unordered pairs after deleting its eleven root rays; none was filled by the transverse planes, and 220 is not divisible by three. Thus this family realizes the largest possible number of *proportional* full transverse spreads in any ordinary Steiner completion. The obstruction for ten slopes allows an asymmetric completion and ignores the labels used on the prescribed planes.

Run `node verify.mjs ./nine-spreads-99-planes.json` to replay all pair and hull checks.
