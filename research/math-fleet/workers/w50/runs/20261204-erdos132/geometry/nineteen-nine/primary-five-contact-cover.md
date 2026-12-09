# Two-color covers in the five-contact equality case

The global ten-site seven-distance exclusion at 5b458fee93a0657b62d178eefddbbbf0871dd96a implies that the union of any two distance graphs has vertex-cover number at least ten. A cover on at most nine vertices would leave ten sites using at most seven of the nine distances.

For the ten eleven-edge primary trees with only two permitted noncommon contact pairs, the old penultimate graph has at least five edges. Equality gives seven outsiders with two old penultimate contacts each. Five have common diameter mates at distinct centers. The other two have the exceptional contact pairs and are joined by the unique outsider penultimate edge. The five common contact chords share one old rank.

Fix the five old penultimate edges and a choice of five common contact pairs with distinct centers. This determines the full diameter-plus-penultimate graph on all nineteen sites. For each old independent set I, a common outsider is available exactly when its contact pair avoids I. At most one of the two exceptional outsiders is available in an independent extension, and one is available whenever either exceptional pair avoids I. If the total available independent set has at least ten vertices, its first ten vertices in indexed order have a nine-vertex complementary cover. Such a profile is excluded.

Only old independent sets of size at least four require inspection, since the outsider graph has independence number six. The implementation enumerates these old sets exactly. For each shared chord rank, it keeps the profiles compatible with the current rank domains, intersects their chosen chord sets to find mandatory edges, and takes the union of support over the remaining shared ranks.

Across the initial old penultimate candidate sets of all ten trees, 426510 contact profiles were tested. Exactly 278908 profiles have a canonical nine-vertex cover and 147602 remain. Every rejected profile’s cover was checked against every edge of its full nineteen-vertex graph. A separate recursive vertex-cover oracle agreed on 4387 sampled profiles. Exact and relaxed domain tests each preserved 4674 supported profiles.

This is an experimental propagation module. On the saved frontiers of orbits 755, 768, and 774 it produced no additional rejection or domain reduction. The source remains separate from the pinned production solver. Root-case and complete-subtree calibration continues before any production integration.
