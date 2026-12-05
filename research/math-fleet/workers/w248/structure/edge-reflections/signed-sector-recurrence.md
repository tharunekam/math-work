# Fibonacci bounds for both signed metric halfspaces at every principal level

For the registered signed group G write Q_j(d)=#{x : |x|=d, |j⁻¹x|=d+1}, where j=S or T. For the projective quotient write q_j for the same sequence (and s,t for the generator images). The theorem holds for every n≥2 and both marked edges:

    Q_j(d+1) ≤ Q_j(d)+Q_j(d−1)   for all d≥3.

This includes all even folded-graph sequences P/(1+z) and both distinct strict-side sequences at odd levels. At the even level n=8 the first four signed values are 1,3,8,12, so the starting index cannot be decreased uniformly. In particular φ^(−d)(Q_j(d)+φ⁻¹Q_j(d−1)) is nonincreasing for d≥3. Below, a sequence and its polynomial have the same name.

## Projective geodesic sectors

A sector defined by any intersection of inequalities d(a,x)−d(1,x)≥c_a is closed under geodesic prefixes. At a prefix p of a geodesic to x, the triangle inequality gives d(a,p)−d(1,p)≥d(a,x)−d(1,x). Select the global shortest-then-lexicographically-least projective spelling of each vertex in a sector, with s ordered before t,t⁻¹. The resulting word tree is still prefix-closed. The projective relations forbid consecutive s's, inverse translation pairs, and y s y for y=t or t⁻¹, since y s y=s y⁻¹ s. From depth 2 on each parent has at most one translation child, and only a translation parent can have a rotation child, of which it has at most one. Consequently the sector counts q obey the Fibonacci bound from d=3. Its deficit q_d+q_(d−1)−q_(d+1) is at least the number of parents at d missing their possible translation child. Indeed writing U_d for translation-ending words, the deficit is the sum of q_d−U_(d+1), U_d−(q_(d+1)−U_(d+1)), and q_(d−1)−U_d. This argument applies to both strict sides, with c_j=1.

## Exact signed rotation-side correction

Put m=⌊n/2⌋. From the two-cutoff theorem for the central lift, δ_k=|−T^k|−|t^k|, 0≤k≤m, equals 2 up to A, 1 for A<k≤B, and zero afterwards. Positive delay implies |t^k|=k and all shortest projective spellings are pure translations. At delay zero some shortest spelling contains s; for a point t^k this spelling can be cyclically rotated to start with s, since initial translations commute with the endpoint. At positive delay |s t^k|=k+δ_k−1: a shortest negative signed lift must contain a rotation, and cycling its initial translations gives one starting with rotation. Conversely prepend a rotation to a shortest spelling of s t^k, choosing its sign to obtain either lift. All other projective points have equally distant signed lifts. The cutoff and central-lift results are proved in the W03 layers note used by the signed sphere recurrence at c6c18b6bbd86f4715256e2c8d8b6f50f6e4555a4.

For n>2 the projective rotation-neighbor of a parabolic point t^k is never in ⟨t⟩. Over that projective edge the four signed vertices form a rotation square. Two opposite heights are k and k+δ_k, the other two are k+δ_k−1 when δ_k>0. Counting the directed S-distance comparisons along that square relative to the doubled projective count gives

    Q_S − 2 q_s = Σ_(k=0..A) w_k (z^(k+1)−z^k)
                  + Σ_(k=A+1..B) w_k z^k,

with w_0=1, w_(n/2)=1 at an even antipode, and the remaining w_k=2. The signed equal-distance polynomial along this marking equals twice the projective one minus 2Σ_(A<k≤B)w_k z^k. The latter correction removes two formerly horizontal directed comparisons for each delayed-by-one projective point.

Unless n is even and A=B=m, the strict-side correction simplifies to −1−z+2z^(A+1)+2Σ_(A<k≤B)z^k. For even n there is no delay one, by distance parity. When n is even and A=B=m it is −1−z+z^m+z^(m+1). In the first case a positive correction to the Fibonacci inequality can occur only at d=A, with size at most four. For d=A≥3 both pure parents t^A,t^(−A) are in the sector because their rotation neighbors have distance A+1. Neither pure translation continuation is a child. If A<B the next exponent has equal rotation-neighbor distance, outside the strict sector. If A=B<m, delay zero gives a shorter spelling or an equally short one starting with s. At an odd wrap the next exponent already has smaller length than the proposed child. Thus two missing translation slots cover even the correction four after doubling q_s. In the even exceptional case the only positive correction is one at d=m−1: both pure parents are strict and their possible children coincide at the antipode. This proves the signed recurrence for S.

## Exact signed translation-side correction

Write l_k=|t^k|. Outside the projective translation cycle its T-neighbor is also outside, so both signed copies have projective distances. Along the cycle, one signed copy has heights l_k, and the other has l_k+δ_k, symmetric under k↦−k. On each half-cycle edge k,k+1 for 0≤k<m its contribution to the oriented strict-side count is z^min(height_k,height_(k+1)) when the heights differ, and zero when equal. Its reflected edge accounts for the reverse orientation; the central odd-level edge is horizontal. Hence the correction is Q_T−2q_t=−1−z+E, with E given in the table.

| Cutoff behavior | E |
|---|---|
| A=B<m | 2z^(B+1) |
| A=B=m | z^m+z^(m+1) |
| A<B=m | z^m |
| A<B<m and l_(B+1)=B | 2z^B |
| A<B<m and l_(B+1)=B+1 | 0 |

For k<A the change is z^(k+2)−z^k. If A<B the edge crossing A becomes flat, cancelling z^A, and the interior of the delay-one segment telescopes. The last boundary, when B<m, compares the unchanged l_(B+1) against B and B+δ_B. Both differ from l_(B+1) by at most one, which forces B+1 if δ_B=2 and permits precisely B or B+1 if δ_B=1. These evaluations give all five rows including wraparound.

For the first row the only expense is two at d=B. The pure parent t^(−B) belongs to the t-sector, because l_(B+1)=B+1. Its negative continuation is not a canonical child, since after the cutoff some shortest spelling begins with s (or a shorter spelling exists). This missing projective slot pays the two after doubling. In the second and third rows the only positive expense is one at d=m−1. The negative pure parent is strict, but its continuation to t^(−m) is tied or nearer to t after wraparound. In the fourth row the expense is two at d=B−1: the negative pure parent is strict since l_B=B, but its continuation t^(−B) has equal distance to t by the hypothesis l_(B+1)=B. The fifth row adds no expense. Arguments about parents are only needed when the specified d≥3. For n=2 the original folded sequence is 1,1,1. This proves the theorem.

The two recurrences bound possible late rebounds in the actual signed halfspaces. The complete vertex-centered unimodality question additionally involves the equal-distance contributions and the sign of successive differences.
