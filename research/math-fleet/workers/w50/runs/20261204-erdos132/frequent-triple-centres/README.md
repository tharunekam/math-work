# Sites that determine a frequent length at least three times

Let h be the number of sites incident to at least three edges of one globally frequent length. With n sites and R canonically rare distances,

    (n−h)(n−1) ≤ 2nR(h+1).

For F globally frequent lengths, every such length occurs on at least 2n+2 ordered pairs. The n−h other sites contribute at most 2(n−h) to its ordered incidence total. The h sites therefore contribute at least 2(h+1) per frequent length and at most h(n−1) altogether. Thus 2(h+1)F≤h(n−1). The other n−h sites contribute at least (n−h)(n−1)−2(n−h)F rare incidences, while the total number of rare incidences is at most 2nR. Multiplying the last comparison by h+1 and eliminating F proves the bound, also when the intermediate subtraction would be negative.

Rearrangement gives h≥n(n−1−2R)/(n−1+2nR) whenever n≥2. For bounded R this requires at least n/(2R+1)−O_R(1) such sites. The proof uses counting alone and applies to symmetric edge-labelled complete graphs as well as to canonical Euclidean distances. Its conclusion requires a triple of different spokes of the **same globally frequent length**. The new intrinsic common-row obstruction in one-circle-moments/ uses a different condition, with a distinguished vertex removed first.

The Lean source uses the actual upstream unordered pairMultiplicity and rareDistances, the row degree `PinnedIncidences.deg` and the previously checked column double-counting identity. A stock grade is required for its four new declarations.
