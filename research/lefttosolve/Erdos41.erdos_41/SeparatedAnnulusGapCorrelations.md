# Primitive positive-gap correlations across separated physical intervals

Let A be an ordinary B₃ set of nonnegative integers and let D=(A−A)∖{0}. Fix an integer H and 0<λ≤1 such that |A∩[0,x]|≥λ x^(1/3) for all real H≤x≤H². The usual lower counting bound on integers gives this version after decreasing λ by a fixed factor. The following estimates require only this finite scale interval. They also hold for any finite A with the same counting lower bound.

Put θ=(λ/12)^3, B=⌈2θ^(−3)⌉, J=⌊log_B H⌋, c₀=(λ²/4)θ^(2/3), and κ=c₀³/48. Assume H≥max((4/c₀)^3,(144/λ)^3,2). For each 1≤j≤J write M=B^j H and use only positive differences a−b with
$$
b\in A\cap(\theta^3M,\theta^2M],\qquad a\in A\cap(\theta M,M].
$$
The two endpoint intervals are disjoint. All endpoint intervals for different j are disjoint as well.

For a shape S={0,u,v} with 0<u<v≤H and u,v,v−u∉D, let n_j(S) be the largest number of translates x+S in this j-th gap set whose six endpoints per translate and endpoints across translates are all distinct. Then **all but at most 10/κ of the J annuli** satisfy
$$
\sum_S n_j(S)\ \ge\ (\kappa/144)H^2 .
$$
Here each point of a translate is a directed difference, with its three positive and three negative endpoints lying in the specified separated physical intervals.

If a prescribed collection I of these annuli has |I|≥20/κ, there is one shape S for which
$$
\Big(\max_{j\in I}n_j(S)\Big)\cdot
\big|\{j\in I:n_j(S)>0\}\big|\ \ge\ (\kappa/288)|I|.
$$
Thus either one scale contains at least sqrt(κ|I|/288) disjoint occurrences of that same shape, or it occurs at that many different scales. The participating annuli can be required to have any specified fixed minimum index separation by taking I to be an arithmetic subsequence. The occurrences in distinct annuli automatically have disjoint actual vertices. Moreover, choosing an independent family within every occupied annulus gives at least κ|I|/288 disjoint occurrences of that S over I.

**Counts in one annulus.** Any interval of real length y≥1 contains ≤3y^(1/3) elements of A, by counting its unordered triples in an interval of length 3y. Consequently |A∩(θM,M]|≥(λ/2)M^(1/3) and |A∩(θ³M,θ²M]|≥(λ/2)θ^(2/3)M^(1/3). The lower counting assumptions apply since θ³M≥H. All differences between these two pools are distinct by Sidon uniqueness. Their number is at least c₀M^(2/3), and they lie in ((θ−θ²)M,M], strictly beyond the preceding scale M/B.

Bin the positive integers through M into M/H intervals of length H. If r denotes a bin occupancy and μ the mean occupancy, μ≥c₀H/M^(1/3)≥c₀H^(1/3)≥4. Since binom(r,3)≥max(0,r−2)^3/6, convexity gives an aggregate count of at least (M/H)μ³/48 ≥κH² triples of gaps in single bins. Each fixes a translate of a three-point shape of diameter at most H. No such translate is counted in different annuli because the gap ranges are disjoint.

**Uniform total cost of exceptional shapes.** A shape with one or two old shifts among u,v,v−u has at most four translates anywhere in D, by the old-adjacency and proper signed-triple argument in PrimitiveDifferencePatternGrowth.md. There are at most H² shapes. If all three shifts are old, the three pairs share one positive or one negative endpoint. Their other three endpoints form a triple of A of diameter at most H. Its outer two points are pinned by one positive old difference in [1,H]. There are at most 8H^(2/3)/λ such differences, by adding each to the anchors A∩[0,H] and applying the proper signed-triple multiplicity two. There are at most 3H^(1/3) choices for the inner vertex and 3H^(2/3) for the common endpoint, with two possible orientations. The all-old count is ≤144H^(5/3)/λ≤H². Across every annulus combined, at most 5H² of the counted triples can have any old shift. Thus at most 10/κ annuli lose more than half of the lower count.

**Matching within each shape.** For an entirely nonold shape, no two of its directed gaps share a positive endpoint or share a negative endpoint. Opposite-oriented coincidences are ruled out by the separated physical intervals. A fixed old vertex occupies each of the six slots at most twice among all occurrences of a fixed nonold shape: for a pair of directed gaps at a nonold displacement, prescribing one endpoint fixes a proper signed three-vertex sum representing a nonvertex and permits at most two choices for the remaining ordered pair. Apply this first to the edges at offsets 0,u and then to those at 0,v. A greedy selection discards at most 72 occurrences for each retained sextet. This proves the first bound. At least |I|/2 annuli in I are good. Sum over them, pigeonhole over at most H² shapes, and use Σ_{j∈I}n_j(S)≤(max_j n_j(S))·|{j:n_j(S)>0}|.

**Exclusion between all cells.** If X consists of the chosen centers of any vertex-disjoint family for this fixed shape, T=X+S has distinct entries, all positive. Both (T−T)∖{0} and T+T are disjoint from D. The first follows from exact old adjacency since no endpoints repeat anywhere. For two distinct cells, an old positive sum would require their arcs to be successive parts of an actual three-vertex path in A. A double cell would require an impossible repeated old gap in that path. Consequently the differences of centers avoid all translates of D by S−S. Every two centers and two different offsets produce a genuine equality between four-term A sums on eight distinct A vertices by expanding the additive rectangle of differences. These finite cross-block requirements do not settle the unrestricted existence question.

The interval-bin counting and sparse fixed-shape example are in PrimitiveDifferencePatternGrowth.md. The positive-gap triangle fact is Claim 1 in Girão et al., *Induced subgraphs of induced subgraphs of large chromatic number*, §3.1.
