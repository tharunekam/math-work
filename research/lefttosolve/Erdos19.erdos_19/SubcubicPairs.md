# Extending a coloring across pair supports

Let `H` be a linear family of subsets of an `n`-element set. Ignore singleton supports, which can be colored privately at the end in an EFL configuration. Let `P` be the simple graph whose edges are exactly the two-element supports. Assume the supports of size at least three have a proper coloring from the palette of `n` colors.

**Extension theorem.** If `P` has maximum degree at most three, the given coloring extends to every pair in `P`.

For an index `x`, let `d(x)` be its pair degree and `b(x)` the number of larger supports through it. The other indices on different supports through `x` are disjoint. Each larger support uses at least two other indices and each pair uses one, so `2b(x) + d(x) ≤ n−1`. At the ends of a pair `xy`, delete from its list all colors used on larger supports at either end. Writing the remaining list as `L(xy)` gives

    2 |L(xy)| ≥ d(x) + d(y) + 2.

Let `Q` be the line graph of a connected component of `P` with at least one edge. At the vertex corresponding to `xy`, the degree in `Q` is `d(x)+d(y)−2`. For subcubic `P` each vertex list has at least its degree in `Q`. It has strictly more whenever `d(x)+d(y)≤5`.

If the component is not cubic, choose a pair with an end of degree less than three. Color the vertices of `Q` by decreasing distance from this pair. Each vertex except the last has a neighbor at smaller distance and therefore at most its degree minus one forbidden colors when it is processed. The last has a list strictly larger than its degree.

In a cubic component take a longest simple path `v₀,…,vₖ`. All three neighbors of `v₀` occur on it. Two of their indices `i<j` have the same parity. The segment from `vᵢ` to `vⱼ` together with `v₀vᵢ` and `v₀vⱼ` forms an even cycle. Its edges induce an even cycle in `Q` even when the original cycle has a chord. Color all other vertices of `Q` in decreasing distance from this induced cycle. They have an unprocessed neighbor when colored. Each cycle vertex retains at least two list colors because at most its degree minus two neighbors have already been colored.

An even cycle is colorable from arbitrary lists of size at least two. Shrink each list to two elements. If all lists agree, alternate the two colors. Otherwise choose consecutive vertices with distinct lists and color the first from its list outside the second's list. Continue around the cycle away from the second vertex, leaving it for last. Only its penultimate neighbor can forbid one of its colors. This completes the extension while preserving all colors on larger supports.

The argument also gives a checkable condition for larger pair degrees. For each component of its line graph, verify that all pair lists have size at least the line-graph degree, and that the component has either an edge with strict list slack or an induced even cycle. The same ordering proves extension. The incidence bound alone proves the first condition if every pair has `d(x)+d(y) ≤ 7`.

The file `PairPalette.lean` contains the incidence-packing inequality, the palette-size bound and its subcubic arithmetic consequence. The even-cycle and graph-ordering arguments above are mathematical proofs. The result is conditional on the heavy support coloring and proves no unrestricted EFL conclusion.

Input revisions are formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Degree-list coloring is classical. This is a direct application to the incidence bounds of the mixed-support subsystem.

The upstream R1 tree already formalizes the subcubic list theorem in
`reductions/Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.lean` at commit
`0b319a3eeccd7cad1847713dd73934b8cfca56a4`. The proof contains
`E19Agent9Subcubic.list_color_connected_rooted`, `list_color_subcubic_edges`,
and `extend_of_deg2_le_three`. The local incidence calculation can use this
result; rebuilding its even-cycle argument would duplicate completed work.
The new direction uses injective heavy colors and permits arbitrary pair degree.
