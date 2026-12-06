# Nonuniform graph lift: anchor-subspace collision suppression

Research continuation of ../collision-grid/EXACT_COLLISION_LAW.md. This is an analytic local construction, not a solution of the asymptotic root or a claim of independent external novelty.

## Statement

Let W be a finite binary vector space and t a translation-invariant triple template, specified by its signs on two-dimensional directions. For any linear subspace H≤W there exists a graph g on W with the following property: every affine plane meeting H but not contained in H has *nonconstant* four graph triangle parities. For planes contained in H, the triangle parity can be prescribed as 1+δf(L), where f:H→F₂ is any function with f(0)=0 and δf(span(u,v))=f(u)+f(v)+f(u+v).

Consequently, for every compatible split A,B in the new one-coordinate lift, and every s∈H, the overlap T_s=A∩(B+s) either has at most two elements or is entirely contained in a single coset of H. Moreover every triple of T_s then has old sign 1+δf on its direction. If the old template restricted to H is internally compatible, choose f with δf=t|H (existence proved in ../README.md). Then **all compatible mixed splits satisfy r_s=|T_s|≤2 for every s∈H**. The theorem also holds for affine anchor cosets after translating the graph.

## Construction and proof

Let π:W→Q=W/H. Choose a graph G on Q, with all edges incident with 0 labelled 0. For each 2-plane L in Q, choose any nonconstant triple of labels on the three edges between its three nonzero vectors. Every edge of Q not incident with 0 belongs to exactly one such triple. Thus all choices can be made independently, giving 6^((|Q|-1)(|Q|-2)/6) distinct quotient graph choices (with the 0-star fixed). For any affine plane in Q containing 0 its four triangle parities are nonconstant: three are exactly those three edge labels and the fourth is their sum.

For distinct x,y in W define

    g(x,y) = G(πx,πy)                    if πx≠πy,
             f(x+y)+1                    if πx=πy=0,
             f(x+y)                      if πx=πy≠0.

For an affine 2-plane P meeting H, the intersection has 1, 2 or 4 points. If exactly one, projection injects P onto a plane of Q containing 0; the four triangle parities pull back from G and are nonconstant. If exactly two, write P={x,x+u,y,y+u} with x,x+u∈H and y∉H, u∈H nonzero. All four cross-coset edges have the same label G(0,πy), hence cancel in every triangle. The triangles with two H vertices have parity f(u)+1 and those with two outside vertices have parity f(u). If four, all edges use f+1; each triangle has parity δf(L)+1. This proves the plane assertion. A switch g(x,y)↦g(x,y)+q(x)+q(y) is harmless.

Now suppose a,b,c are distinct in T_s. The opposite layer contains a+s,b+s,c+s. The three 3+1 tetrahedron equations (one for each of those opposite vertices) require the graph triangle parities on the three triangles containing s of the affine plane P=s+span(a+b,a+c) to equal t(a,b,c). The fourth triangle parity is their sum, since each of the six graph edges appears twice in the sum of the four triangle parities. Thus all four parities must equal the old sign. For s∈H, the plane assertion forces P⊆H. Hence a,b,c all belong to a single H-coset and their old sign is δf(L)+1. If |T_s|≥3 and it meets more than one H-coset, pick three with at least two different cosets, a contradiction. For compatible H, t|H=δf and no triple survives. QED.

## Consequences for counting structured surviving pairs

For H-compatible old templates, writing A_q,B_q for fibers over q∈Q, double counting the pairs whose sum lies in H gives

    Σ_q |A_q||B_q| = Σ_{s∈H} r_s ≤ 2|H|.

This removes all split pairs with larger common-fiber mass *deterministically*, rather than imposing the unbiased probability 2^(-E+|A+B|-1) on them. In particular the unshifted diagonal A=B cannot survive if |A|≥3 (even H={0}); any translated diagonal with translation in a compatible H is also excluded. For general H (including a hyperplane), at each anchor s∈H either r_s≤2 or all representations come from one common quotient fiber and its overlap triples have the complementary local profile δf+1. Thus repeated-sum mass distributed across multiple fibers is constrained even without a compatible anchor subspace.

The result does not control s outside H, and the restricted quotient graph family has much less entropy than the unrestricted graph family. It does not prove an asymptotic dimension-raising recurrence. A useful next step is to control the remaining single-fiber overlap profiles or combine multiple anchor families without destroying the mixed constraints. The independent exhaustive finite audit checks the plane assertion and direct 3+1 equations, with arbitrary old signs and compatible H signs separately. Counts: {"templates":100,"planesMeetingAnchor":160524,"oneAnchor":53508,"twoAnchors":53508,"fourAnchors":53508,"overlapTriples":2457680,"compatibleAnchorTriples":1228840}. Core Boolean identities are candidates for pinned Lean, not a formalization of the entire construction.