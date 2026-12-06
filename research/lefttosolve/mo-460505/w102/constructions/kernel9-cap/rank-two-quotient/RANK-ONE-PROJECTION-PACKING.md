# Rank-one projection packing excludes W_J=24 and most W_J=15 profiles

Conditional continuation of FIXED-HOST-ORBIT-BUDGET.md and WEIGHTED-MOMENT-OBSTRUCTION.md (2507715d7fd16bdd463ad2f5d273370cd1627e46). It concerns a rank-two common-fixed-host elementary-nine linear action in the regular ternary translation model only. No constructive reservation or root status changes.

**Theorem.** The remaining section weights are W_J=6 or 15; W_J=24 is impossible. If all non-H host orbits have size nine, then W_J=15 implies W(H)=27. If three size-three host orbits occur (possible only for gamma=0 and all at one fixed short in J), then W(H)<=18. In particular all nine profiles with gamma=1 and all eighteen profiles with gamma=0 of the preceding budget reduce to the rows stated below.

## Twelve E-orbits and a packing rule

Recall E={t=0}, H={u=t=0}, J={u=t=r=0}. The 108 nonshort projective directions of E outside H split into twelve nine-point K-orbits. Their keys are (projective u direction, normalized r in F3). This follows from the translation h->h+wu in E for u!=0. In any free host orbit of length nine, if one member contains a nonshort direction in a given E-orbit, the orbit of that direction covers all nine of its points across the nine distinct hosts. Thus two different host orbits cannot consume the same E-orbit key. Nor can a representative of a free host orbit contain two distinct nonshort directions with the same key, since its two translated incidence families would double-cover the orbit.

Let U be a host with rank-one t projection and trivial K stabilizer. Its intersection with E has dimension two, and its intersection with H has dimension at most one. If that latter intersection has dimension one, its point q must be short (H already consumes all its nonshort points).

* If U is disjoint from H, its intersection with E projects isomorphically onto the two-dimensional u-space. It is the graph of linear h(u),r(u) maps. Its four E directions are all nonshort and consume the four keys (projective u direction, r(u) at the normalized representative), one for each projective u direction.
* If U meets H at q, first suppose q lies in J. Choose e in U intersect E outside H, with u_e nonzero. There is a nonzero w with wu_e in the vector line q, since field multiplication by u_e is invertible. The map g_w then preserves the two-space U intersect E (it fixes q and adds a vector on q to e). Consequently U and g_w U share two vector dimensions, forcing equality by the host intersection rule. This contradicts freeness. Thus q is outside J and has nonzero r coordinate. The three nonshort E directions represented by e+j q, j in F3, have one normalized u direction and exhaust all three r values. A free host orbit of this type consumes the three keys over that single u direction.

A free rank-one orbit of the first type cannot coexist with one of the second type, because its graph has a key over every u direction. Moreover two free rank-one orbits of the first type cannot coexist: their linear r(u) functions agree on a nonzero u, since their difference maps a two-dimensional space to a one-dimensional space. They would consume a common E-orbit key. Therefore either there is exactly one free rank-one orbit disjoint from H and no other free rank-one orbit, or all free rank-one orbits meet H outside J and consume disjoint entire three-key fibers.

## Case A=0

Here all 108 other hosts have free K orbits of length nine, and there are exactly B=W(H)/9 free rank-one orbits. We know B is 1,2 or 3. For B>=2 the preceding packing rule forces every one of these B orbits to meet H outside J. Each contributes nine hosts to the degree of a fixed short outside J, hence contributes three to its weight. Thus W(H)-W_J>=3B, or W_J<=6B. For B=1 simply use W_J<=9. Since the previous moment obstruction gives W_J in {6,15,24}, B=1 or 2 permits only W_J=6, and B=3 permits W_J=6 or 15. The weight 24 never occurs.

The rank-two host orbit partition is now more explicit if B>=2. The B free rank-one host orbits consume all three E keys over B distinct u directions. Of the 12-B free rank-two orbits, exactly 2B meet H: the total sum of degrees above the base host is 3 W(H)=27B, hence there are 3B other host orbits meeting H, including the B rank-one ones. The remaining 12-3B rank-two orbits are disjoint from H and each consumes one E key. In particular if B=3, the only three rank-two orbits disjoint from H consume the three keys over a single residual u direction. This pins a new quotient packing requirement for constructive searches in the invariant cap model.

## Case A=3

By the moment obstruction this occurs only for gamma=0 and the three nonfree orbits have one common fixed short q in J. Each of them consumes one E key with r=0, and their three u directions are distinct. There is only one u direction whose three keys are still unused by these nonfree orbits. Thus any free rank-one host orbit meeting H outside J must use exactly that remaining u direction, and there is at most one. The preceding no-mixing and graph argument shows that there is at most one free rank-one host orbit in total. The nine hosts in the three nonfree orbits give W(H)=b>=9 and, with the free rank-one count, W(H)=9+9 F_rank1<=18. Again W_J cannot be 24. For W(H)=9 it is 6, while W(H)=18 permits 6 or 15. If W(H)=18 and the one free rank-one host orbit is disjoint from H, its r graph must be nonzero on the three u directions already used and zero on the residual one; this follows from the one-dimensional kernel of a nonzero linear functional on the u-space.

## New exact profile frontier

The allowed necessary profiles are now:

| gamma | j=|Q intersect J| | A | W_J | W(H) |
|---|---:|---:|---:|---|
|0 or 1|1|0|6|9,18,27|
|0 or 1|2|0|6|9,18,27|
|0 or 1|2|0|15|27|
|0|1|3|6|9,18|
|0|2|3|6|9,18|
|0|2|3|15|18|

There are 7 numerical profiles for gamma=1 and 12 for gamma=0. The result is a direct finite-dimensional incidence proof independent of the field signs beta and of the cap-only hypergraph searches. These are necessary-condition survivors, not realized geometries. No Lean-kernel or upstream root acceptance is asserted.
