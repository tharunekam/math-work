# Strict stride 89 for the original ranks by rounding the modular-tile cut

Every sequence of occupied signed sphere radii with successive gaps at least **89** is unimodal at every principal level. On either side of the first median a, the comparisons are strict in the expected direction. In particular every mode is within 88 of a, g_a≥379N/20379, and any failure of adjacent unimodality must appear in a contiguous window of at most 177 original ranks. The earlier tile argument gave stride 239. The improvement comes from choosing which boundary tiles to include before applying the surface inequality.

Use the congruence surface estimates and their sources in marked-expansion-and-strict-stride.md. A slightly tighter evaluation of the same time t=2 in the implicit Cheeger–Buser inequality gives the surface Cheeger constant h>141/800. Indeed √(π/2)>1.2533, 1−exp(−975/2048)>.37878 and arcosh(e²)<2.69315. The attached rational certificate checks the needed elementary bounds (π>3.14159, with the usual Machin series). Truncate at height Y=29 and write

    L=log(2Y/√3),    S=log 3,    H=(141/800)(π/3−1/Y)−1/Y.

For a set C of projective tiles let b be its number of exterior boundary vertices, M the smaller of the sizes of C and its complement, and W(C) its boundary side length below Y. The smaller-side truncated-area argument gives H M≤W(C). We will apply it to a modified set, retaining control in terms of the **original** b.

At each exterior boundary tile y write t∈{0,1,2} for the number of translation sides facing C and s∈{0,1} for the rotation side facing C. Its original contribution is tL+sS. If y is added, the individual change to W is (2−2t)L+(1−2s)S. When several eligible tiles are added at once, adjacent new tiles can only lower the final perimeter compared with adding up these individual changes: their common side disappears instead of being charged twice. Include y when the individual change plus H is negative. If J is the set added, M decreases by at most |J|. Hence

    H M ≤ W(C∪J)+H|J|
        ≤ Σ_(exterior boundary y) min(tL+sS, (2−t)L+(1−s)S+H).

Each minimum is ≤L+H. For (t,s)=(0,1) use S≤L, for (1,0) use L, for (1,1) use the second option L+H, and for (2,0) or (2,1) use S+H or H. Thus the **original** exterior vertex boundary satisfies b≥[H/(L+H)]M. The same proof allows parallel projected translation sides at n=2, or that six-cycle can be checked directly.

As in the earlier proof, sorting signed fibers by whether zero, one or two of their lifts are present and inspecting the rotation squares takes a projective factor c to a true signed factor c/(1+c). We obtain, for every signed subset A of size at most half,

    |∂⁺A| ≥ [H/(L+2H)] |A| ≥ (379/10000)|A|.

For the final numerical comparison use L<3.5112 and π>3.14159; the inequalities have rational outward margins. This derivation uses the original S,T components of each tile boundary and counts exterior vertices.

Now (379/10000)(10379/10000)^88>1. Iterating the signed expansion on closed balls before the first median, and on the closed neighborhoods of the complementary upper tails after it, proves strict order between positive ranks separated by at least 89 on the same side. A spaced subsequence has at most one comparison crossing the median. Both immediate median-side expansions give B_(a−1),T_(a+1)≤10000g_a/379, yielding the stated median mass. If a strict local minimum plateau contains the median, its two larger flanking ranks must each be within 88 of the median. If the plateau is on one side, its length is at most 88 when compared with the larger rank on that same side. The adjacent conjecture is consequently equivalent to unimodality on all contiguous windows of at most 177 ranks. The physical corpus through 1024 still gives the much smaller empirical crossover three.
