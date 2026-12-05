# Equality patterns of the 10,099 thirteen-site words

The five source tables reduce to **325** classes under permutations of the thirteen sites and arbitrary permutations of the realized distance labels. For each input the maps below identify all 78 unordered edges with the representative. The representatives have pairwise different degree profiles. Thus the integer 325 has separate upper and lower certificates.

| Number of rare lengths | Input words | Classes |
|---:|---:|---:|
| 3 | 4,595 | 69 |
| 4 | 4,997 | 214 |
| 5 | 495 | 40 |
| 6 | 3 | 1 |
| 7 | 9 | 1 |

A colour is rare when it occurs on one to thirteen unordered edges. A single equality pattern can have multiple Euclidean realizations. Consequently these counts are about labelled-edge equalities in the source inventory. They do not count plane similarity classes or prove the external completeness of the geometric classification.

## Upper certificate

Read the input words in file order ten-core-0.tsv through ten-core-4.tsv, in the five SHA-pinned input files. The representative table gives an input index for every class. In maps-0.tsv through maps-4.tsv a thirteen-character hexadecimal string sends each representative vertex to an input vertex, starting at vertex 0. The colour string sends each representative octal digit to the input digit. Each string is a permutation. The verifier checks the image colour on every edge, for a total of 787,722 comparisons.

## Lower certificate

For each edge colour take the thirteen vertex degrees in the subgraph of that colour and sort them. Then sort the list of colours' degree vectors. A site permutation preserves each sorted degree vector and a colour renaming permutes the vectors. The resulting invariant distinguishes every one of the 52,650 pairs of listed representatives. The independent checker verifies this directly from the root words.

## Replay

From the run directory, execute `node checks/check-thirteen-word-orbit-certificates.mjs`. To regenerate the certificates, execute `node checks/classify-thirteen-word-orbits.mjs /tmp/thirteen-word-orbits`. The generator enumerates tied colour orders, refines cells by colour-neighbour counts, and branches over every unresolved vertex choice. The short checker uses only the stored bijections and invariants and does not invoke canonical labeling.

The Lean orbit transfer is in `finite/ReindexedPattern.lean` and `finite/PhysicalWordOrbits.lean`. Kernel verification of the complete membership theorem is tracked separately from the exact certificate replay.
