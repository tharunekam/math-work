# The 267 templates one stage below a Steiner 13-section

There are 267 isomorphism types of 24 triples on thirteen points having no repeated pair. This small catalogue supplies every candidate hitting the current 24-triple [upper bound in the six 66-point designs](README.md). The concrete incidence tables are recorded for subsequent embedding searches.

Exactly six pairs are missing. Their graph has even degrees because every triple through a point accounts for two incident pairs. An even graph is a union of edge-disjoint cycles, so with six simple edges it is either a six-cycle or two triangles. The triangles are disjoint or meet in one point.

When the missing pairs are two triangles they can be added, and these are the unique two triples that complete the system. We therefore classify unordered pairs of deleted triples in the two Steiner triple systems on thirteen points under their full automorphism groups. The cyclic system gives five orbits of intersecting triples and four orbits of disjoint triples. The noncyclic system gives 39 and 28 respectively. These 76 incomplete systems are mutually nonisomorphic because the completion is unique.

For a six-cycle leave, label its points 0 through 5 in order. The ten potential neighbors of 0 in retained triples are 2, 3, 4 and the seven remaining vertices 6 through 12. The five triples at 0 pair these neighbors. An internal pair among 2,3,4 can only be 2,4, because the other two pairs belong to the leave. Renaming the seven remaining vertices gives just two initial lists of pairs:

* 26, 37, 48, 9-10, 11-12.
* 24, 36, 78, 9-10, 11-12.

The exact-cover search for the remaining nineteen triples chooses a still-missing pair with the fewest surviving triples, tries each, and removes all triples sharing a pair with the choice. The two stars respectively give 14,176 and 14,400 completions in 109,526 and 133,585 visits. All legal point bijections act as a dihedral symmetry on the six-cycle and permute the other seven points. For each of the twelve choices on the cycle, the star at the preimage of zero forces the images of its outside partners in the mixed pairs. The other outside pairs can be permuted and reversed arbitrarily to put the star back into its normalized form. Grouping the 28,576 normalized completions by these isomorphisms gives **191** six-cycle types. Two are anti-Pasch, which matters if an embedding enumeration uses a Pasch anchor.

The [literal 267 systems](partial24.json) record the chosen representatives. The six-cycle entries include their full automorphism orders, counts of normalized copies and Pasch counts. Run [the checker](partial24.cjs) with `node partial24.cjs` to rebuild the file. This is a catalogue of abstract templates. Their possible embeddings at the 24-triple upper bound require a further incidence test in each target design.
