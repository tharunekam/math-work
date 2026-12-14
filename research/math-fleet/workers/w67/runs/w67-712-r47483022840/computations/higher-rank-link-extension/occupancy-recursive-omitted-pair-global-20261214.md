# Global omitted-pair graph optimization at pinned rank six

Root IN_PROGRESS; disjoint lower construction only. The preceding graph compression expresses the numerator as B(v)+m L+w D+t_3 E, where v=q-z is the number of nonisolated vertices, B(v)=C+binom(v,2)f_0+v(q-v)f_1+binom(q-v,2)f_2+binom(q,3)g_0, L=-f_0+(q-2)(g_1-g_0), D=g_2-2g_1+g_0, E=g_3-3g_2+3g_1-g_0. Both D,E are nonnegative by the integral representation.

For v>=2, every positive degree d is at most v-1, so d(d-1)/2 <= (v-1)(d-1)/2. Summing over nonisolated vertices proves w <= (v-1)(2m-v)/2. Every triangle uses three wedges, so t_3 <= w/3. Therefore the graph numerator is at most

    B(v)+m L+(v-1)(2m-v)(3D+E)/6.

Its slope in m is L+(v-1)(3D+E)/3. Whenever that is strictly negative, the upper envelope over all possible m is attained at m=ceil(v/2), using the degree sum. The empty case v=0 has m=0; v=1 is impossible. For even v the envelope is attained by a matching on v vertices (and the remaining isolates). For odd v the envelope need not be attained, but remains a valid upper bound.

At r=6,q=8 with the preceding pinned rate parameters and mandatory plus optional whole-profile missing set, exact arithmetic verifies negative slopes for every feasible positive v and strict upper envelope below the perfect matching score for every v<8. For v=8 the envelope at m=4 equals the perfect matching score; strict slope excludes m>4. With eight nonisolated vertices and four edges all degrees equal one. Thus the 105 perfect matchings are the unique optimizing graph class among ALL 2^28 simple graphs, not just the earlier binom(28,4) fixed-size family. No graph enumeration required. The certified lower density floor is unchanged: 55665894370472388379896787594009211039487304212323/10^50. This is a restricted exact optimum, not an unrestricted density equality.

The same bound is an all-rank sufficient criterion for any q=r+2 and profile rates with D,E>=0. The replay consumes the preceding exact coefficient receipt and verifies each integer comparison without rounding.
