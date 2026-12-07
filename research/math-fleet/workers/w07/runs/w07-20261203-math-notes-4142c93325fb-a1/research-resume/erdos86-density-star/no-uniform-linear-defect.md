# No uniform linear defect bound for star optima of half density

For c=4ᵗ, t≥2, let n=5c+t+1. There exists a spanning square-free single-star lexicographic optimum on Qₙ, at exactly half the cube's edge density, with

    D/2ⁿ = (c^(3/2)−c−√c)/4.

Thus no finite constant C bounds D by Cn·2ⁿ in the proposed class. The examples have D of order n^(3/2)·2ⁿ and obey D=o(n²·2ⁿ). They leave the original asymptotic Erdős problem unresolved.

## A regular positive-surplus core in 4ᵗ dimensions

Give each edge a sign + if retained and − otherwise. Start with Q₄ minus either square-blocking perfect matching in [the finite construction](counterexample.md). Every square has sign product −1 and the incident signs sum to 2 at every vertex.

Inductively group 4ᵗ coordinates into four blocks of length 4^(t−1). Put uᵢ equal to the bit parity of block i. Let fᵢ(u) be the edge sign in the Q₄ base in direction i. The edge (i,a) at x has sign fᵢ(u) times the (t−1)-level edge sign in direction a at the vertex of block i. The definitions at the two endpoints agree. A same-block face inherits the inner sign product, since fᵢ is constant along that block's edges. In a two-block face the inner signs occur in identical pairs, and the outer Q₄ signs give product −1. Thus all faces have one or three retained edges. If the inner sign sum is h, the new sign sum is h·Σᵢfᵢ(u)=2h. By induction the graph in dimension c is regular with sign sum √c and degree r=(c+√c)/2.

### Every core star maximizes cardinality

At a vertex v of any graph signed with product −1 on every square, write sⱼ(v) for its incident signs. On direction indices define the tournament W with i→j if sⱼ(v)sⱼ(v⊕eᵢ)=+1. The square-product rule makes the two orderings of i,j have opposite signs. A conflicting pair must consist of a currently negative direction and a currently positive one, since the two outer signs have to equal +1. For i negative and j positive, they conflict precisely when i→j in W. A matching by such arcs covering every negative direction proves the original star maximal in cardinality: each matched pair contributes at most one, and all unmatched directions are positive.

For the Q₄ base let m be the sole negative direction at v. It dominates the three positive directions in W: any such square has its only absent edge at v in direction m. The three positive directions form a directed cycle. To check this, at the neighbor along each positive direction i the reverse i-edge is present, and the m-edge is also present because the (i,m) square has a unique absent edge. Exactly one of the two remaining incident edges at that neighbor is present. Thus each positive direction has one outgoing arc inside the triple.

In the product construction W consists of four blocks. Between distinct blocks i,j the two inner signs in s_(j,b)(x)s_(j,b)(x⊕e_(i,a)) cancel, so all arcs have the orientation of the outer Q₄ tournament. Within one block the two outer signs cancel, so the tournament there is the inner one. The positive/negative labels inside the three positive outer blocks are inherited; those inside the negative outer block are reversed.

We prove simultaneously that negative-to-positive arcs match every negative direction, and positive-to-negative arcs can match all but at most the sign sum's worth of negative directions. The base Q₄ has the first property and its one negative is uncovered by the reverse arcs. For the induction let the inner graph have P positive and M negative directions, h=P−M>0. In the three positive outer blocks match all M negatives in each to positives in the next block around the directed triangle. There remain 3h unused positives in that triangle. Inside the negative outer block the inner reverse matching covers at least M−h pairs, leaving at most P−(M−h)=2h negative directions unmatched there after the sign reversal. Each such direction dominates every positive in the triangle, so all can be matched. For the reverse assertion, the inner forward matching inside the negative outer block covers M of its P negative directions after reversal. Use the three triangle arcs to match to every negative in each positive outer block from positives in the preceding block. At most h negative directions remain unmatched overall, within the permitted new bound 2h. This proves the induction.

The core is therefore regular, square-free and cardinality-optimal at every star. A size-preserving nontrivial star change in a regular graph increases D by the number of changed neighborhood pairs as in the finite construction.

## Facets with a shared core

Put g=c and use n₀=c+4g horizontal coordinates (z,x), with z in the preceding c-dimensional core. Use that identical core in every facet. In a sparse facet the 4g coordinates in x carry the g-group construction with offsets 0,1,4,6 modulo g and the disjoint label shift on odd z-parity, exactly as in the last section of [the finite proof](counterexample.md). At a fixed z its g cliques cap the horizontal x-star by g. A z-edge changes the chosen sibling label in every group, so no mixed square is full. The whole sparse facet is regular of degree r+g, and separate caps on z- and x-directions prove every star cardinality-optimal.

In a dense facet use the ordinary checkerboard rule for every x-direction, selected when the parity of all (x,z)-bits other than its own is even. Write A for the current x-directions. Its missing x-directions form a clique; any one conflicts with every one of the r currently retained core directions. Thus including a missing x-direction gives at most |A|+1+c−r old edges, strictly fewer than |A|+r since 2r−c=√c≥4. At equal cardinality the x-star is unchanged and the core star still has r edges. All core neighbors have the same horizontal degree: their core degrees equal r and the x-directions reverse as a set when any z-bit changes. Any different equal-size choice therefore increases D.

Take m=t+1 new outer coordinates y and use the universal checkerboard rule there, selected exactly when the parity of all other bits is even. Choose one sparse facet and 2ᵐ−1 dense facets. All outer/horizontal squares have exactly one outer edge and each outer/outer square has one edge in each direction. These faces are square-free and contribute zero to D.

The missing outer directions at a center form a clique. Taking one of them forbids all r retained core directions in the neighboring facet, because the missing outer edge becomes present after any core flip. This leaves at most c−r core directions. In a sparse facet the x-star still has at most g directions. In a dense facet it still has at most |A|+1 because its missing x-directions form a clique. Relative to the previous horizontal size one loses at least 2r−c in a sparse facet and at least 2r−c−1 in a dense facet. With 2r−c≥4 a single new outer edge cannot recover the loss.

Without a new outer edge, tying total cardinality requires retaining all current outer edges and tying the original horizontal optimum. The outer degrees of all horizontal neighbors are the same, since every horizontal flip reverses the outer statuses. Thus the preceding strict equal-cardinality checks remain valid. Every genuinely different star is strictly worse in the full graph.

## Density and defect

Let s=√c/2 denote the core surplus above c/2. The dense facet has mean surplus s above n₀/2 and D=0: its pure core squares have odd size, its checkerboard squares are adjacent pairs, and its mixed squares have one checkerboard edge. The sparse facet has mean surplus s−g. It is regular, and its normalized defect from the regular-degree identity is

    (s−g)²/2 − (4g+c)/8 = g²/2−sg−g/2,

using s²=c/4. The sparse fraction is 1/2ᵐ=s/g. The outer directions have zero mean surplus and contribute no signed faces, giving total mean surplus s−g·s/g=0 and

    D/2ⁿ = (s/g)(g²/2−sg−g/2) = (c^(3/2)−c−√c)/4.

Using one additional outer bit with only one sparse facet instead gives strictly more than half the edges, with half the displayed normalized D. Both families have D/(n·2ⁿ) tending to infinity.
