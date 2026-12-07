# Explicit uniform contraction of every small even signed upper tail

For every even n≥2^(10^14) and every nonempty upper tail of the **original signed** metric with population V_j≤n^(10^−12),

    g_(j+1) ≤ (1−10^−12) g_j.

The very large threshold and the small exponent give explicit constants in an asymptotic result. The more general quantitative conclusion below compares the actual amount of descent to the homology of the entire induced collar.

Write U for the projective population at distances at least j, z for that at j+3, t=h_(j+2), Δ=h_(j+1)−h_j, and

    Q = 1+Σ_C τ(C)+max(0,−Δ).

For every j≥1 and sufficiently large even n one has U≤10^7 Q. All ingredients and constants appear below. In particular a true signed rebound at j≥3 requires a fixed positive density of excess homology Σ_C(τ(C)−1)_+/U as n→∞ (ignoring the bounded tails, which strictly descend). This statement does not require U to be small.

## Count the defective sites

In the notation of mixed-collars.md the component Euler equalities give Σ(k+E+1)≤3Q, since β≤τ and b₀≤1. Hence, on summing,

* F−3Q≤t≤F+6Q. At most 9Q high sites lie outside the normal shared sides; indeed t−(A−a)≤3(k−β)+2a+u.
* There are at most 9Q normal unshared sides with a high endpoint. At most 6Q faces have an exceptional side.
* With n_i the number of faces with i normal shared sides, n₀+n₃≤4k+3E≤12Q. Also n₁=2(k−β+a)−2n₀+n₃≤18Q. Thus at most 45Q faces lack the required two normal shared sides and a shallow/middle unshared side, or have an exceptional side.
* Of the remaining faces, discard the at most 36Q with an irregular exterior attachment at their unshared middle. If its third edge reaches a high other than a normal shared high, the preceding 9Q bound costs at most 27Q incidences. An uncovered shallow of degree two costs at most 3E≤9Q further incidences. The regular unshared low has a predecessor outside the collar. Hence at all other faces the exterior attachment is a shallow leaf, exactly as in polynomial-even-tail.md.

The directed chain graph now has v=A−a normal shared sides and at least F−81Q edges. It has undirected degree at most two and indegree at most one. Since v−F≤β≤Q, at most 82Q vertices have indegree zero. At most 164Q have undirected degree less than two. Removing all of them leaves every unaffected position with precisely one entering and one exiting edge. In the *unmodified* chain discard all sites within fifty chain steps of any of those ≤246Q marked positions. A radius-fifty interval has at most 101 vertices. Including the at most 9Q high sites not on normal shared pairs discards fewer than 100,000Q sites. After the same exclusion on the opposite side by inversion at most 200,000Q high sites have been discarded. Discarding a face can only break its two adjacent chain positions; it cannot create an unmarked exit from an intact chain. Within eleven original steps one cannot traverse more than 24 chain positions since successive marked points of a retained face lie in that face or one of its two chain neighbors. An intact cyclic chain of bounded length cannot wrap at the large n considered below; its dual cycle would have bounded length.

## One more middle-layer count removes the older sector theorem

There are at most A+B≤2F+k covered middle sites. An uncovered vertex at j+1 has degree three inside U_j. If it has a high neighbor, that high cannot be a normal shared endpoint, since every edge there is contained in complete faces. This accounts for at most 27Q uncovered middle sites. If it touches a shallow vertex of degree two in the collar, that shallow must be uncovered, since a covered shallow has its other edge outside U_j. This adds at most 2E≤6Q. Any remaining uncovered middle has three shallow leaf neighbors and forms a whole star component, so there are at most 3Q of these. We have proved

    h_(j+1) ≤ 2t+45Q,      z≤2E≤6Q.

The genuine three predecessor channels from polynomial-even-tail.md yield h_(j+1)+z≥3(t−200,000Q). Therefore t≤600,051Q. Finally U=h_j+h_(j+1)+t+z≤5t+97Q<10^7 Q. This argument uses the literal ten-step tests, not the asymptotic large-power version. The latter also proves existence of an absolute constant without computing it. At n≥2^(10^14) all finite integral identities in the proof lift: the marked lengths needed for the six-step offsets, ten-step paths and at most 32 powers of the four-mark matrices are less than 200, whereas the systole σ exceeds log₂(n−1).

## Apply the dual girth estimate, including bounded populations

From README.md the sum of (τ−1)_+ is at most U log₂(2U)/L with L=floor((σ−1)/4); and the number of positive-rank components is at most 4U/σ. The exact elementary entry-size bound gives σ≥log₂(n−1). At the specified n we may use σ≥0.99 log₂ n and L≥σ/5. Suppose first U≥10^10. Since U≤V_j≤n^(10^−12),

    (1+Στ)/U ≤ 1/U+4/σ+log₂(2U)/L < 10^−9.

Consequently h_j−h_(j+1)≥(10^−7−10^−9)U. The original signed drop is at least twice this difference minus eight, and g_j≤2U+4. Even after this slack it exceeds 10^−12 g_j.

If U<10^10, every component's incident dual graph has size ≤2U and girth at least σ/2, hence τ=0 for all components. For n this large and V_j this small one has j≥3 (the radius-two signed ball has at most 17 vertices and |G|≥n). A nontrivial faceless component gives Δ_C≤−2 in the component Euler equality; a component with any face has β=0,k≥1,b₀=0 and gives Δ_C≤−3. A singleton contributes −1. Thus if U contains at least two projective vertices the total projective drop is at least two. The established signed correction to 2h has upward increment at most two at each even radius j≥3 (structure/terminal-signed-rank-one.md), so the signed sequence drops strictly. When U is empty and g_(j+1)>0, the two signed rotation neighbors of a height-(j+1) point would project to a site of height at least j, a contradiction. If U is a singleton and g_(j+1)>0, this signed point must split over T^k with k≠0 modulo n, since a mixed shortest word supplies its opposite central sign and an equal signed length. Parity and the two-step sign gap put the shorter height at j−1. Each of the distinct projective points T^k s and s T^k has height at least j: both its signed lifts are one right, respectively left, rotation from the given high sign. They are distinct by their matrix entries for n≥4 and k≠0. This contradicts the singleton hypothesis. Therefore these cases have g_(j+1)=0. Any strict integer drop with g_j≤2·10^10+4 is already larger than 10^−12 g_j.

The conclusion concerns every later adjacent rank of this upper tail as well. On a completely unrestricted upper tail, near-flatness forces Στ to be a positive fraction of U by the displayed bound, since a signed near-flat step differs from its projective counterpart by at most an additive constant. The unicyclic components themselves account for at most 4U/σ. This proves the stronger excess-density obstruction.
