# All eight sections, all three central pencils, and 110 rooted planes

This labeled partial structure for the 133-point problem realizes the eight 65-direction sections, the three full pencils at directions 1, 2 and 3, and 110 distinct six-direction blocks. All 208 line incidences of the eight prescribed non-root Steiner planes belong to the supplied rooted planes. The table has 2,266 actual lines covering 6,798 of the 8,778 physical pairs. All seven physical points 0 through 6 already have their complete stars of 66 lines. The rooted packing covers 1,650 of the 2,145 direction pairs.

The verifier explicitly rebuilds the signed STS(13) on each of the 110 root blocks by exact cover with the mandatory external rows held fixed. It checks the resulting table against `ambient-lines.txt`. Each of the 30,680 noncollinear triples in the 118 prescribed planes generates its entire plane. The specific physical filling has a 14-point closure from the seed [1,3,16], so it cannot itself be enlarged to a full solution. The table gives partial feasibility for the coupled signed configurations.

## Exhaustive projection inventory

A thirteen-direction support of an external plane whose 26 lines all have owners among the supplied blocks must meet every one of these blocks in 0, 1, or 3 directions. Every pair of chosen directions must already have a block in this packing, and that block must contain exactly a third chosen direction. Conversely those conditions induce an STS(13) on the support.

An exhaustive finite search fixes the two least directions in a potential support, then chooses an additional admissible direction on each unfinished pair-block. If a proper closed subset is encountered, it branches over all compatible unused labels. All 71,226 search states yield exactly the eight prescribed supports. They all contain the noncoplanar direction triple 1, 2, 3. Its eight physical endpoint choices already generate the eight prescribed planes. Consequently any additional external plane of a future completion of this packing would have to use at least one further direction block. The earlier full catalogue census bounds matched induced lines by 22, 24 and 24 even after arbitrary relabeling. These eight 26-line supports also preclude embedding this packing into any of the three listed complete direction designs.

Run `node verify.cjs` here. It checks signed planes, whole point stars, all projected pair owners, the claimed closure and the exact census. A full direction design would have 143 blocks. The missing 33 blocks and the global ambient extension are open.
