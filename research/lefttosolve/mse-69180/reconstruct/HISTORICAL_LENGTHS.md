# Strut lengths in the Perkel graph model

The 171 visible edges in the φ⁴ construction use 17 named families from Ed Pegg's file. Relative to a family's own standard unit, there are eight lengths. Here φ = (1+√5)/2. These counts were derived from all 171 exact displacements.

| Family-relative factor | Edges | Family-relative factor | Edges |
|---|---:|---|---:|
| φ⁶ | 8 | 2φ⁷ | 5 |
| φ⁷ | 14 | 2φ⁸ | 13 |
| φ⁸ | 55 | 2φ⁹ | 4 |
| φ⁹ | 70 | | |
| φ¹⁰ | 2 | | |

A strut's raw XML `len` measures the multiplier of its stored native axis. Comparing lengths across named families requires including the family's fixed unit. The exact family factors, stored axis lengths and native render orientations appear side by side in `witness-solid-phi4-native-poses.json`. The 57-node, 171-edge model reopens in vZome core 0.14.0. Its 228 individual solid meshes agree vertex by vertex and polygon by polygon with the independently published solid-connector catalogue. [Pinned vZome release](https://github.com/vZome/vzome-core/releases/tag/0.14.0) · [Maintainer's solid and coordinate catalogue](https://gist.github.com/vorth/b6294348ebfb7846d7cbe29f1ec38b9f)

## Historical files

The 2011 question permits strut types already defined in vZome. Its author describes directions determined by the golden coordinate system. His source uses an ordinary endpoint join 16 times, as well as direct strut creation, rotation and hiding. Replaying the source and dividing its edge vectors by the appropriate family unit gives φ², φ³, φ⁴, φ⁵ and 2φ⁴ among its 171 visible edges. [Question and author’s comment](https://math.stackexchange.com/questions/69180/can-the-57-cell-be-made-in-vzome-without-strut-crossings) · [Author's native file](https://www.mathpuzzle.com/57cell.vZome)

The official vZome regression archive groups the following files under 2008. Its 0.14.0 tag resolves to commit `4949704f0de0d598fd6c5f2535fececb086b3471`. The XML versions, settings, edit attributes and individual file SHA-256 values are recorded in `historical-length-evidence.json`. Each source file was independently re-fetched from the pinned upstream commit and its hash checked.

| Archived file | Evidence |
|---|---|
| [July labyrinth model, v2.1.1](https://github.com/vZome/vzome-core/blob/4949704f0de0d598fd6c5f2535fececb086b3471/src/regression/files/2008/07-Jul/14-Sam-labyrinth/laby3Dfullcube3Dmembranes.vZome) | Yellow stores a length control with scale 12, ordinary unit 1 and divisor 1. |
| [August foam model, v2.1.1](https://github.com/vZome/vzome-core/blob/4949704f0de0d598fd6c5f2535fececb086b3471/src/regression/files/2008/08-Aug/11-Brian-foam/weairePhelan5.vZome) | Blue stores scale 7 and ordinary unit 1. Yellow stores scale 7 and ordinary unit 2. Both divisors are 1. |
| [August converted model, v3.0 beta 2](https://github.com/vZome/vzome-core/blob/4949704f0de0d598fd6c5f2535fececb086b3471/src/regression/files/2008/08-Aug/03-Brendo-bugReport2/convertedTo300.vZome) | Two actual red StrutCreation edits store raw length pair (34,55) = φ¹⁰. Actual yellow edits store (21,34) = φ⁹ and (13,21) = φ⁸. |
| [September star tangle, v3.0 beta 2](https://github.com/vZome/vzome-core/blob/4949704f0de0d598fd6c5f2535fececb086b3471/src/regression/files/2008/09-Sep/20-Scott-green120cell/greenBlue-osculatingStarTangle-withStand.vZome) | Two actual StrutCreation edits store (6,10) = 2φ⁵. The saved purple control stores scale 7. |

The 2014 implementation documents the distinction between the family unit, a user-selected unit, the optional half-length and a power of φ. It calls the four ordinary presets supershort, short, medium and long. Their respective exponents are 2, 3, 4 and 5. The historical XML above corroborates larger scales and doubled units. The retrieved software release and historical files do not identify a universal 2011 maximum or establish retail availability of these sizes. [Pinned desktop length controller](https://github.com/vZome/vzome-desktop/blob/f41e93a8c42087ad34bf6fee1571997cb671c6c9/src/main/java/org/vorthmann/zome/app/impl/LengthController.java)

## Construction with two presets

The file `witness-solid-phi4-preset-join.vZome` constructs all 57 final nodes with 410 supershort and 662 short struts. Each temporary strut has factor φ² or φ³ relative to its named family's native unit. A chain reaching one final node from another uses the positive integer decomposition of its displacement into these two consecutive powers. A spanning tree and one temporary path from the origin suffice to position every node.

After the temporary rods and 1,016 auxiliary points are hidden, the history selects the 171 required endpoint pairs, two points at a time, and applies the ordinary JoinPoints command to each one. The final scene has precisely 57 connectors and 171 single, straight struts. This uses the same endpoint-join operation as the 2011 exemplar. Every visible connector and strut has the same native pose and the same complete world-space polygon surface as the direct construction. The independent check `check_preset_history.py` compares the two replays and verifies each temporary length against the named catalogue. The result is recorded in `witness-solid-phi4-preset-reopen.json`. These two executable constructions separate the historical control question from the demonstrated ability to reach all nodes and join each required pair using stock operations.
