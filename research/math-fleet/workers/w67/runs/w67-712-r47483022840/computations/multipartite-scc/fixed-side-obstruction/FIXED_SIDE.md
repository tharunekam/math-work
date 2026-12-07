# A fixed-side support-reduction obstruction

Consider the bipartite tournament on left vertices a₀,a₁,a₂,a₃ and right vertices b₀,b₁,b₂,b₃. The arcs aᵢ→bᵢ form the diagonal and every other cross arc is reversed. Its six alternating squares use the pairs of matching indices i,j. Delete the ordinary face {aᵢ,bᵢ,bⱼ} for every i<j. These six deletions cover all six alternating squares. The complete complemented family has 36 ordinary faces. After the six deletions it has 30 and no tetrahedron, as independently checked by enumerating all triples and quadruples in the script.

Take t=1 and fix the four right weights to (7,5,4,1)/16. Constrain the sum of the four nonnegative left weights to 1. The right outgoing weight at bᵢ is 1−aᵢ. Thus the local K6 functional is exactly

    F(a) = Σᵢ [3 bᵢ aᵢ² + cᵢ aᵢ],
    cᵢ = 3(1−bᵢ)² + 6 bᵢ Σ_{j>i} bⱼ.

In the last summation the index satisfies j>i. Its unique constrained minimum occurs at

    a* = (175,2475,4153,333)/7136,
    F(a*) = 8353011/3653632,
    λ = 37881/14272.

The exact polynomial identity

    F(a)−F(a*) = Σᵢ 3bᵢ(aᵢ−aᵢ*)² + λ(Σᵢaᵢ−1)

is checked coefficient by coefficient in rational arithmetic. All bᵢ and aᵢ* are strictly positive. Consequently every left vector with at most three positive entries and the same fixed right weights and left total has a strictly greater value. The proposed step of always reducing one side to three neighbourhood classes while keeping this functional from increasing fails even on this tetrahedron-free 4×4 template.

The displayed minimum exceeds 1. A support-reduction argument that applies only to a putative violating configuration remains an available research direction. This example identifies a limitation of an unconditional fixed-side minimization argument.

Run `python fixed_side_exact.py`. The packet records the complete command output, its zero exit status and the source Git blob. All arithmetic uses the Python standard library.
