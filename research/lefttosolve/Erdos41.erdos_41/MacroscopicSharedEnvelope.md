# Complete limiting envelope for shared colored triple-sum translates

Let three pairwise disjoint finite color classes in an integer B₃ set each have size at most m. Let D be their largest individual diameter, and let B(t) count colored triple-sum translates by t with a shared summand. The shift is nonzero and outside A−A. Write τ=|t|/D when D>0. The limiting extremal value of B(t)/m² for m→∞ and τ tending to a fixed positive value is

    3/(2+τ)                              for 0<τ≤1,
    3h/(3h+1), h=floor(1/(τ−1))         for 1<τ≤2,
    0                                     for τ>2.

More precisely, for any target τ₀>0 the displayed value is the supremum of the limit superiors over all sequences of examples with |t|/D→τ₀ and m→∞. The finite upper bounds come from MacroscopicSharedShifts.md and MacroscopicShiftStaircase.md. The function is continuous on the first range and upper semicontinuous at the endpoints of the steps. Sharp constructions on the second range are in MacroscopicShiftStaircase.md. The following construction attains every ratio in the first range. At τ₀>2 one may take arbitrary finite B₃ sets and an unrealized shift with that limiting ratio, or use the construction at τ₀=2 with a slightly enlarged shift and unconstrained scaling as described at the end.

## Scheduling integer records for 0<τ≤1

Fix a rational τ=p/q with 2≤p≤q. Scale both integers together first if the original numerator is one. Take q record nodes. Use one color for the q edges of a directed horizontal cycle through the nodes. For the second color split the nodes among p nonempty vertical paths. Attach the beginning and end of each vertical path to an additional reservoir vertex; even a one-node path then has two distinct edges. Every record node has one incoming and one outgoing edge of each color. A graph edge will become a single integer vertex of the indicated color. The node imposes one intended positive difference of two pair sums.

Give the initial and final vertical edges of each path heights 0 and 1. At a node in a path of length ℓ (counting nodes), the outgoing vertical edge is higher than the incoming one by 1/ℓ. The horizontal increment assigned to this node is δ=τ−1/ℓ. The q increments total qτ−p=0. Order them on the horizontal cycle so that their partial sums fit in an interval of width at most one. Starting from zero, choose a negative unused increment when the current sum is nonnegative, and a positive one when it is negative, as long as possible. If the needed sign has run out, the remaining steps progress monotonically to zero (zero steps are immaterial). The partial sums stay between min(0,min δ) and max(0,max δ); the width is at most one because the vertical increments lie in (0,1]. Translate the horizontal levels to have minimum zero. Assign the heights on the vertical paths in the order in which their nodes occur in this cycle. Every edge height sₑ is now rational and lies in [0,1], and every record has outgoing-minus-incoming total τ. Multiplying all heights and τ by one common positive integer gives integral heights, vertical span d and shift parameter u with u/d=τ.

## Integral cycle tags and B₃

Use M disjoint copies for each ordered assignment of horizontal and vertical colors from (1,2),(2,3),(3,1). Ground all the reservoirs at potential zero. In each gadget choose a spanning tree and its signed fundamental cycles, one per edge outside the tree. Give each fundamental cycle C its own formal coordinate. For a graph edge e, its coefficient in coordinate C is +1 if the cycle traverses it forward, −1 if backward, and 0 otherwise. Coordinates for different gadgets are independent.

Replace the cycle coordinates by successive powers of K≥16 and let H be the next power. Encode an edge as the positive integer

    Xₑ = (1+sₑ)H + Σ_C εₑ,C K^index(C),

where sₑ is now the integral height. The magnitude of the lower term is less than H/(K−1). Each intended record has integer displacement t=uH, since the signed contribution of every cycle coordinate at a node is zero. Every vertical path spans d in the high parts, each horizontal cycle lies within [0,d], and every color is vertical in some gadgets. Thus the measured maximal color diameter D satisfies |D/H−d|≤2/(K−1).

Suppose a signed coefficient vector c on the edges arises by subtracting two unordered sums of at most three terms on each side, with the same number of terms. If the encoded difference is zero or t, reduction successively modulo K forces every cycle coordinate of c to vanish. Its coefficient has absolute value at most six in each such coordinate, and K≥16. Vanishing on the fundamental cycles implies that c is an integer potential difference on graph edges. Indeed, define an integral potential along the tree paths from the reservoir. Every edge outside the tree then has the prescribed difference by its fundamental-cycle identity. Choose the sign convention cₑ=α_from(e)−α_to(e). Summation gives

    Σₑ cₑ sₑ = u Σ_nodes α.

The common high offset drops out since the subtracted tuples have equal cardinality.

Every nonempty set of record nodes in a gadget has at least four boundary edges. For a proper nonempty subset the horizontal cycle contributes at least two, and a vertical path containing one of the selected nodes contributes at least two more as it begins and ends at the reservoir. For the whole node set the boundary has 2p≥4 edges. A similar assertion holds for multiple independent gadgets by addition. Consequently a potential with both a positive and a negative value has total variation Σ_edges |α_from−α_to|≥8. Sum the boundary sizes of the positive and negative node sets. An edge between those sets counts twice and its variation is at least two. All other counted edges have variation at least one.

For an equal triple sum the potential has sum zero. Any nonzero potential with this sum has both signs and hence absolute coefficient sum at least eight. A difference of two three-term multisets has absolute coefficient sum at most six. Thus the multisets agree, proving integer B₃. The same argument applied to distinct edge labels excludes coincident vertices. For displacement t the potential has sum one. An absolute coefficient sum at most six again forbids both signs, so the potential is one at exactly one node and zero elsewhere. Its four incident edges are distinct. This rules out t as a single-vertex difference, identifies every pair record with its unique node, and shows that each translated triple pair has one additional common vertex.

## Cardinality and range

A gadget contains q horizontal and q+p vertical edges. The three cyclic color assignments give exactly m=(2q+p)M edges of each color. There are 3qM pair records. Choosing any of the m vertices of the remaining color for each record gives distinct colored triple translates, so

    B(t) = 3qMm,      B(t)/m² = 3q/(2q+p) = 3/(2+τ).

Send M,K→∞ to obtain the desired rational limiting ratio. An irrational ratio in (0,1) follows by first choosing rationals tending to it and choosing K large enough at each stage for the actual diameter ratio to tend to the same target. These finite examples allow their diameter to grow freely as m grows.

For completeness, zero is attained above ratio two with genuine shifts outside A−A. One may take the τ=2 sharp family from the staircase proof, where all three colors occupy a common interval of total span D+o(D). Choose an integer shift nearest τ₀D for any τ₀>2. Eventually it exceeds the span of all vertices; it exceeds twice every individual color diameter as well. Hence it is outside A−A and no pair record exists.

The companion verify_macroscopic_cycles.mjs builds the spanning-tree fundamental cycles, checks the height identities, and enumerates all ordinary integer triples and translates for ten cases. They include τ=7/9 with 73,150 unordered triples and B(t)=675, and τ=2/11 with 64,824 unordered triples and B(t)=792. The question of a cubic-bounded infinite B₃ sequence remains open at this checkpoint.
