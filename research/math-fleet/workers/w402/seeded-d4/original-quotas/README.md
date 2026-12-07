# Completing only the currently named vertex quotas

For the distance-four marked diagram, the first two names already have their full degree two. Each other vertex named on the input board needs at least three neighbors. Allow a total of up to 21 labels and relax the degree requirement for every vertex first introduced by this test. If these original quotas cannot all be met, the original board cannot be embedded in a counterexample.

The replay chooses the old vertex with the fewest eligible spare neighbors, then tries each distinct batch large enough to fill its missing degree. Old labels are chosen in increasing order. New labels are introduced consecutively after the old labels. A real completion supplies the required batch, and its as-yet-unnamed neighbors can be assigned these new labels in any order. A branch ends successfully as soon as every original quota is met. This success supplies only a solution to the relaxed conditions.

An old candidate is excluded when its new edge would close an existing simple path of length 3, 7 or 15. Raising a vertex to degree at least four is excluded if it has a marked neighbor or a neighbor already known to have degree at least four. These are consequences of the marked-degree and edge-minimal hypotheses of the original reduction. Degrees and positive edges only increase, making the set of eligible old labels monotone during a batch. The two marked labels remain unavailable throughout. The computation needs no forbidden 13-vertex diagram hypothesis.

The exhaustive replay rejects 739 of the 803 original boards. On the original DFS order this leaves 132 nodes, with 68 first rejections. The individual tests used 7,154 calls in total and at most 2,276 calls for one board. Two separately written implementations agreed on every rejected board and on the aggregate call count. These counts measure a search tradeoff. Timing the whole registered proof requires a formal soundness proof and an ordinary-kernel benchmark. The existing canonical distance-four proof runs independently.

Run `node replay.mjs` in this directory to reconstruct the 803 original boards and compare every decision to the stored integers.
