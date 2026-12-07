# Free intercept in the fifth codegree moment

Let p be the tetrahedron Turán density, U = 179920412317534044 and D = 322560000000000000. For a seven-vertex tetrahedron-free triple system H, let c be its released column numerator, e its edge count and s its number of unordered vertex pairs of codegree five. The following integer inequality holds pointwise.

    24 c + 52546344352 s + 78923640288 (e − 15) − 91891235616 ≤ 24 U.

To check it, use the marked-pair enumeration for s ≥ 1, and the maximum six-vertex deletion enumeration for e ≥ 16. The computed edge strata contain respectively 951025530, 632746695, 321990095, 119222810, 29751225, 4380425, 285600, and 3570 labelled systems for e = 16 through 23. The star enumeration has 143988 marked representatives and 32838758 valid completions of a fixed pair. When s = 0 and e ≤ 15, the released inequality c ≤ U suffices. Three tight labelled masks are 268402627, 32767 and 17420722131. They have (e,s) = (23,0), (15,6), (19,0), respectively. The exact rational optimization and its dual at the stated objective are in edge-free-intercept.json. All 379 constraints were checked using integers.

For the stationary extremal distribution the released flag-algebra decomposition gives Dp ≤ E[c] and E[e] = 35p. Jensen's inequality for the codegree of a uniformly random pair gives 21p⁵ ≤ E[s]. See CODEGREE-MOMENT.md for the sampling argument. Take expectations and divide by 672 to obtain

    11520004110606265 p + 1642073261 p⁵ ≤ 6425730909771811.

The left side is strictly increasing on the nonnegative reals. At denominator 10³², the adjacent numerators 55778893474463602243072523814880 and 55778893474463602243072523814881 give strict opposite polynomial signs. Hence p < 0.55778893474463602243072523814881.

The source FreeCodegreeStarMargin.lean formalizes the averaging and strict numerical conclusion. The complete physical incidence and column bridge needs kernel verification. This computation uses the published certificate of Jeong, Park, Im, Lee and Yang, pinned at 28b83b6f215cb886d2abdc89b33fdae3f17a7e3f. The exact value of p remains open.

Reproduce with the pinned release JSON, score-multipartite.cjs and score-dense.cjs, followed by edge-box-margin.cjs 15 free. Use the archived dense-shards.cjs outputs to reproduce the two largest edge strata in smaller ranges.
