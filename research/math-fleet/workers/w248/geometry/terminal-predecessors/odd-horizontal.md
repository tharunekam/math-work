# A two-rank equal-height obstruction at odd as well as even principal levels

Let h_r be the projective sphere sizes and U=Σ_(r≥j) h_r. Let B be the number of undirected **right** projective edges whose endpoints both belong to the same rank r, for the two values r=j+1,j+2. Let H_s count the actual signed right edges by the same rule in the registered four-mark graph. Distinct rotations at a signed matrix are separate neighbors when n≥4; each undirected physical edge is counted once. For all sufficiently large n, of either parity, put

    Q = 1 + Σ_C τ(C) + (h_j−h_(j+1))_+ + B.

Here C ranges over the induced projective upper components after completing their native faces. Then **U≤100,000 Q**. In particular, for n≥2^(10^9), an actual signed nondecrease at a nonempty upper set with V_j≤n^(10^−6) requires

    H_s ≥ 2.45·10^−6 V_j − 18.

Thus a fixed fraction of the actual population in marked equal-height edges in these three ranks is necessary for a rebound in a growing odd upper tail of this size. The fraction and additive tolerance are conservative. The unconditional even theorem remains stronger because its topology has no horizontal edges.

## Bookkeeping without bipartiteness

Use the same F,k,β,A,B' (write B' for the number of unshared covered rotation pairs), b₀ and Euler characteristic as in mixed-collars.md. A component C has b_i shallow vertices with i neighbors inside C and all deeper vertices have all their three neighbors in C. Consequently the unweighted degree/Euler equality

    Δ_C=2τ+2F−2+b₀−b₂−|U_(j+2)∩C|

is valid with horizontal edges. Charge all b₂ vertices and every vertex at height ≥j+2. A covered pair with zero charge necessarily has two middle endpoints, at j+1; count o_A shared and o_B unshared pairs of this kind. A covered pair with exactly one charge is normal and has middle/high or shallow/middle endpoints. (Shallow endpoints of any covered pair have within-C degree two.) Let a,b count the double-charged shared and unshared pairs, and u uncovered charged sites, E=a+b+u. Then exactly,

    Δ_C=2τ+β−k−2+b₀−E+o_A+o_B.

The total o_A+o_B over all components is at most B. Thus Σ(k+E+1)≤3Q. Every deep vertex in U_(j+3) is either an uncovered charge or on a double-charged pair; z:=|U_(j+3)|≤2ΣE≤6Q.

All A₀=A−a−o_A normal shared sides have middle/high endpoints. Their middles must have a shallow predecessor via one of the two in-face translations. Each such predecessor lies on a normal unshared side, or on a double-charged unshared shallow/shallow side. Both shallow endpoints of the latter can be used. This is the only modification to the earlier injection: each chosen shallow in-face predecessor is still distinct. Write b_LL for the number of such double shallow unshared sides. The number of normal unshared pairs with a high is at most

    B'−b−o_B−A₀+2b_LL.

An exceptional unshared pair with one of these two shallow endpoints has no high. Every other double-charged pair has at most two high endpoints. Thus t=|L_(j+2)| satisfies

    t ≤ A₀ + (B'−b−o_B−A₀+2b_LL) + 2a + 2(b−b_LL) + u
      ≤ B'+2E.

In particular F−4Q≤t≤F+6Q and at most 10Q high sites lie outside normal shared pairs. The number of normal unshared sides with a high is at most 3(k−β)+a+o_A+b ≤3k+E+B≤10Q.

For each face let q be its count of normal shared sides. Of the Σ binom(q,2) direct translations joining such sides, each nonhorizontal one gives a unique origin of a mixed high-to-high continuation via a middle rotation. A middle with a high rotation neighbor must have at least one lower translation, so there is at most one such continuation per high origin. A horizontal direct translation is at j+1 or j+2 and belongs to just one face, hence there are at most B of them. It follows that Σ binom(q,2)≤t+B. The identity binom(q,2)=q−1+[q=0]+[q=3] and Σq=2A₀ give n₀+n₃≤4k+4E+3B≤15Q. Also n₁≤2(k+a+o_A)+n₃≤23Q.

## The retained regular chains and the original marked images

Discard the faces with q≠2, with an exceptional or zero-charge side, with an unshared high instead of an unshared shallow, or with a horizontal edge. After removing the first three defects, a face has exactly one shallow vertex and therefore cannot contain a horizontal edge at j. Its remaining equal-height possibilities are only j+1 and j+2; at most 2B remaining faces meet such an edge. These four exclusions total at most (15+23+8+10+2)Q=58Q faces.

As in six-mark-contraction.md the exterior translation of an unshared middle must go to an uncovered shallow leaf except on O(Q) further incidences. A high exterior neighbor is not a normal shared endpoint (its translations are covered), costing ≤30Q incidences. An uncovered shallow of degree two costs ≤9Q. A middle neighbor along this exterior translation is horizontal, costing ≤2B≤2Q. The unshared shallow has a predecessor outside the upper set and no other edge to the rest of the collar. Thus at most 99Q faces in total were discarded.

On remaining faces the same oriented direct translation graph of normal shared pairs has maximum degree two and indegree at most one. Since A₀−F≤β≤Q, the number with indegree zero or degree less than two is ≤300Q. Excluding their three-step chain neighborhoods and the high sites outside normal shared sides, then applying inversion, costs at most 2(10+7·300)Q=4220Q high sites. These sites have been removed on both the right and the left. All other high sites admit the three individually injective and mutually disjoint channels of the six-letter proof. On every retained face there is no horizontal edge, and at its exterior shallow leaf the second test mark really leaves U_j; opposite-side translating a high chain still preserves all its intermediate vertices in U_j. A neighbor image may now have height j+2. Such images are endpoints of horizontal right or left edges at that rank, at most 4B distinct sites by inversion. Hence

    h_(j+1)+z+4B ≥ 3(t−4220Q).

Covered middle sites can occur two to one zero-charge rotation pair, giving at most A+B'+(o_A+o_B)≤2F+k+B. An uncovered middle can see a high outside the normal shared pairs (≤30Q), an uncovered shallow of degree two (≤6Q), another middle (≤2B), or only shallow leaves (one standalone star component, at most 3Q). A covered shallow cannot meet it by an uncovered edge, as its third edge exits U_j; this uses only the distance inequality for a real geodesic. Consequently h_(j+1)≤2t+53Q. Combining with z≤6Q and the three channels gives t≤12723Q and

    U≤5t+113Q<100,000Q.

This establishes the finite inequality, without using any horizontal edge at rank j and without importing a parity assumption at any step.

## Returning to the signed graph

In any modulus a projective site with unequal signed heights must have a pure translation as the shorter sign, since flipping any rotation in a shortest word gives the other sign at the same length. The shortest lower sign is T^k of length |k|_n and the gap is at most two. Consequently at most two projective sites per rank split. Except for edges incident to these sites, a horizontal projective edge lifts to a genuine signed horizontal edge at the same rank. Their total across the two ranks satisfies B≤H_s+12. Also 0≤V_j−2U≤4, hence |g_j−2h_j|≤4. At an actual signed nondecrease the projective difference satisfies (h_j−h_(j+1))_+≤4. The dual-graph homology/girth estimate in README.md uses the integral tree of native faces and holds at odd levels as well. At the displayed large n and V_j≤n^(10^−6) it gives Στ/U<5.1·10^−6. The finite inequality yields

    H_s ≥ (10^−5−5.1·10^−6)U−17 ≥ 2.45·10^−6 V_j−18.

The independent literal checker odd-horizontal.cjs reconstructs all signed and projective distances, native faces, every component, all horizontal edges, charge excesses, and mixed continuations at every odd n=5,…,29. It tests the Euler equality on 3,198 actual components across 208 two-rank horizons and 643,620 component-vertex incidences. It found 2,162 zero-charge covered rotation pairs, so this exception is genuinely exercised. The actual groups comprise 96,288 signed matrices, with 20,296 signed and 7,692 projective horizontal edges. Raw results are in odd-horizontal.json.
