# Global Steiner optimality criterion for omitted-set precoverage

This optimizes only the repeated-fibre lower construction at fixed q=r+t, clock rates and fixed mandatory/optional profiles, not the unrestricted root. Assume both absent-label factors are active, as in the preceding shadow theorem. Its notation is used here; divide the unnormalized score by r! and put R=(r-1)/2. Let m=|H|, s=|Sh(H)|, u=q-t+1, and D=tm-s (shadow multiplicity excess).

Every shadow face has u extensions to a t-set; marked t-sets each contain t shadow faces. Thus sum j n_j = u s-tm. Also sum j b_j=m(q-t). A pair of distinct marked edges in a (t+1)-set has intersection a unique (t-1)-face, and conversely. Hence sum choose(j,2)b_j = sum_F choose(d_F,2), where d_F counts blocks containing a shadow face. Because 1<=d_F<=u, this is <=uD/2. In particular sum (j-1)_+ b_j<=uD/2.

The integrals f_j and g_j are nondecreasing convex sequences: pointwise their j-dependence is a nonnegative multiplier times a geometric sequence in the inverse of the removed clock factor (or equivalently successive differences increase as fewer factors remain). Define A=(f_t-f_0)/t, B=g_1-g_0 and K=(g_{t+1}-g_1)/t-B, all nonnegative. Chords give f_j<=f_0+jA; g_j<=g_0+jB+(j-1)_+K (use the chord from 1 to t+1 for j>=1). Consequently, relative to the empty marked family, the normalized score increment is bounded above by

m L - D P,

where L=-f_0+(q-t)(tA+R B), P=u A-R u K/2. Both inequalities are exact for Steiner S(t-1,t,q): all unmarked t-sets have j=t and every (t+1)-set contains at most one block, with D=0.

Set m0=choose(q,t-1)/t. If a Steiner system exists and L>0, P>0, L-tP<0, it is globally optimal among ALL t-uniform marked families: for m<m0 use D>=0, and for m>m0 use D>=t(m-m0), since s<=choose(q,t-1). For m=m0 equality requires D=0, so each shadow face is covered exactly once and the shadow is complete. All such designs tie. This is a sufficient criterion, not a claim that it is necessary.

Exact directed arithmetic at t=3 tests seven pinned profile-rate rows. The strict signs hold for r=5,6,7,8; among these q=9 admits an STS, so at r=6 every STS(9) and only those families globally maximize over 2^84 triple families at the pinned q/rates. The previously published floor is reproduced. For q=8,10,11 the divisibility obstruction rules out STS. The signs do not certify ranks 9,10,11. Independently the cyclic STS(13), developed from {0,1,4} and {0,2,7}, supplies a new explicit rank-10 witness; its exact density is in the replay. The incidence identities and cap are exhaustively checked over all 1024 triple families on five labels, plus both explicit designs. All claims concern the lower strand only. No registered-root proof or new Lean credit.
