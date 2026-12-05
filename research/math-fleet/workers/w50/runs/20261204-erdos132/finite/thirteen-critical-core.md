# The critical thirteen-site case

With thirteen sites, seven lengths and at most two rare lengths, exactly two lengths are rare and their multiplicities sum to at most eight. The remaining five lengths each occupy at least fourteen edges. Of the 46 arithmetically possible sorted histograms, 45 have a length of multiplicity at most three. In those 45 cases one can delete one endpoint from each edge of the scarce length, then take any ten remaining vertices. This yields a ten-site set using at most six lengths.

The sole remaining histogram is `[4,4,14,14,14,14,14]`. Even in this case, two incident edges of either rare length allow deletion of their common endpoint and one endpoint of each of the two remaining edges. Consequently any configuration without a ten-site six-distance core must have this exact histogram and both rare graphs must be four-edge matchings. Their union can have shared vertices between colours.

The exact extension calculation in `checks/thirteen_over_six_distance_cores.py` evaluates the seven-length budget on every ten-site core in the published catalogue. For each three-point extension it counts the 45 old edges, 30 cross edges and three new edges. Each distinct resulting profile is independently verified against all 78 distances. This computation covers core-containing cases. Excluding the exceptional pair of matchings geometrically is an additional obligation when the search finds no counterexample.

A. Amit and Claude, *The largest planar seven-distance sets*, Proposition B, source revision `2291ca086a40cbe91af37edcaaa608d5d0b4cab1`, seven-distances/paper/seven-distances.tex.
