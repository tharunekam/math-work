# Positive density forces empty rectangles at all corners of a diagonal cube

The prior supersaturation estimate is about the roots of empty rectangles one at a time. It also forces compatible copies at many different roots, without any lower bound for one-step stability of their indicator.

Fix positive integers s,t, a nonnegative integer u, and n≥s+t+2u with n>s+t. Let H⊂Q_n be square-free of edge density ρ. In using the second-moment bound below suppose ρ≥1/2, write β=2ρ−1 and η=max(0,β²−1/n). Choose a uniform root x and s+t distinct uniform ordered directions I,J, of respective sizes s,t. Call a root good if every one of the st mixed coordinate squares of types (i,j)∈I×J through it is empty. Put

    a = max(0, η^(st) − binom(s+t,2)/n).

By the earlier two-Jensen estimate in ROOTED_EMPTY_RECTANGLE_SUPERSATURATION.md, the chance that iid directions are distinct *and* the root is good is at least a. Conditioning the labels on distinctness makes the good probability at least a, since the normalizing probability is at most one.

From the other n−s−t directions choose 2u distinct ordered directions a₁,b₁,…,aᵤ,bᵤ uniformly. For each ω∈{0,1}^u put

    x_ω = x ⊕ ⊕_{l: ω_l=1} (e_(a_l) ⊕ e_(b_l)).

Then the probability that the *same* ordered labels I,J give good rectangles at **every one of the 2^u roots** x_ω is at least

    max(0, a^(2^u) − binom(2u,2)/(n−s−t)).                            (1)

For fixed s,t,u and fixed positive density excess the lower bound is positive for all sufficiently large n. The tested axis sets can be sampled in advance, with all labels distinct. The 2^u supporting (s+t)-subcubes are disjoint, and corresponding roots lie at Hamming distance twice the distance between their ω labels.

## Proof of the replication step

For fixed I,J let f(x) be the indicator of the good-root event. On the remaining d=n−s−t directions let P average a single uniformly chosen coordinate flip. It preserves uniform measure, is self-adjoint, and fixes the constant function. Consequently for every real g,

    E_x,a,b g(x)g(x⊕e_a⊕e_b) = <g,P²g> = ||Pg||² ≥ (E g)²,

where a,b are independent with replacement and the norm is with uniform probability. No connectedness condition is needed even though P leaves the fixed I,J bits unchanged.

Initially also sample all 2u extra directions with replacement. B_v denotes the expected product of f over the 2^v translated roots after v steps. Conditional on the first v pairs, let g(x) be their product. Using another independent pair and the displayed inequality, then Jensen over the first v pairs, gives B_(v+1)≥B_v². Thus B_u≥(E f)^(2^u). Average over distinct I,J and use Jensen again to obtain ≥a^(2^u). The probability of any collision among the new labels is ≤binom(2u,2)/d. Subtracting this bound and conditioning on no collision (if its probability is positive) gives (1). For u=0 this argument just recovers the original statement.

The two-flip translation is essential to this argument: a uniform parity class has density 1/2 and contains no adjacent pair. The conclusion asserts empty squares on a cube of diagonal roots, not on all intermediate one-flip sites and not throughout any ordinary subcube. It does not exclude distinct external blocking paths that prevent adding edges back in an optimal graph.

There is a precise limitation for edits confined to the interiors of the supporting fibers. More generally let B be a common set of free coordinates and choose any collection of its parallel coordinate fibers whose fixed-bit strings have mutual Hamming distance at least two. Within each chosen fiber arbitrarily change only edges with directions in B, leaving all edges between fibers alone. No ambient square meets changed edges in two distinct chosen fibers. A square having a changed B-edge either uses two coordinates in B (then it lies in one fiber), or uses one B-coordinate and one fixed coordinate (then its two B-edges have neighboring fiber labels). Two distinct chosen labels cannot be neighbors. It follows that the simultaneous edits are square-free exactly when each edit is square-free by itself relative to the original graph, since every square sees either no edit or a single fiber's edit. Edge gains add. Thus replication at the diagonal roots cannot by itself enable a coordinated profitable change of their interiors in an exact maximizer. A useful interaction would have to change inter-fiber edges or include nearby intermediate fibers.
