# Nine exterior Steiner planes on 133 physical points

This witness realizes all eight physical endpoint words on the four cap directions 0–3 together with a ninth exterior STS(13). Its 13 directions are 2, 3, 24 and 52–61. It takes the positive endpoint of each ray. The physical line {5,7,49} is common to this ninth plane and two of the original eight planes. Of the remaining six original exterior planes, four meet the ninth plane in one point and two are disjoint from it.

There are 108 rooted Steiner planes, including all 13 root planes on each of directions 2 and 3. Directions 0 and 1 each occur in 12 root planes. All 117 specified physical planes have 13 points and 26 lines. In their union there are 2226 different physical lines covering 6678 distinct point pairs. The 108 root blocks cover 1620 direction pairs. The nine complete projected sections are distinct; the full 143-block, 1,320-exterior-plane model remains open.

The ninth plane uses ten rays unused by any of the first eight planes. The pencil constraints on rays 2 and 3 were completed by assigning the fourteen outside rays to their available positions and respecting the ninth section's intrinsic pairs. To complete the other required root-block precursors, the search selected one six-direction enlargement per precursor subject to pairwise uniqueness; its additional compatible blocks give the displayed packing.

Run `node verify.cjs` to check all root blocks, all physical third points, the 78 pair incidences in each STS(13), every pairwise plane intersection and every exterior line's containment in a root plane. The standalone replay imports the same physical checker that verifies the adjacent eight-plane witness. Pass `--all-lines` to print all 117 plane tables.

## Ten simultaneous exterior planes

A second 133-point witness realizes the same eight cap lifts and two lifts of the ninth projected support. The extra pair agree on exactly the physical line {5,7,49} and differ on all ten other directions. Consequently four of the ten exterior planes contain that physical line. This is a configuration of ten physical STS(13) on nine distinct direction supports.

The ten-plane model has 108 root blocks, all 13 root planes through each of directions 2 and 3, and 118 physical planes in total. Their 2226 distinct lines cover 6678 physical pairs. The ten labeled exterior tables, their physical signs and all 108 direction blocks are in `ten-planes.json`. Run `node verify-ten.cjs` to check the complete incidence data; `--all-lines` prints all physical tables.
