# A common-contact outsider's old minimum neighbor

The H=5 equality case has five outsiders with two old contacts sharing a diameter mate. Normalize the short radius to1 and put one outsider at the origin, its old mate at(t,0), and its two contacts at(-h,b) and(-h,-b). Then h²+b²=1, 0<b≤1/2 and D²=1+2ht+t².

For another old point W at radius t, a shared diameter contact would place it at separation at most2bt≤t from the designated mate. The established strict separation of old sites excludes this. Both contact distances of W are therefore at most1, placing W in the cone hx+b|y|<0.

Let B be a diameter mate of W. The triangle inequality gives |B|≥D-t. The inequality2Dt<1 gives |B|²>D²-1. The two contact distances of B are at mostD, placing B in the same cone. Since |B|≤1, the cone's angular width gives W·B≥t(2b²-1)>-ht. This contradicts |W-B|²=D²=1+t²+2ht.

The scalar source currently proves the component bounds and cone inner-product bound. The diameter contradiction and shared-contact reduction are the next source steps. Native acceptance and finite-set transport remain pending.

The H=5 trees have an induced three-edge diameter matching. Its existing ordinary geometric bound D≤2/sqrt(3), together with t<2(D-1)/sqrt(3), implies2Dt<1 and5t<1. Exact graph witnesses and the independent full H=5 counting argument are being recorded by the endpoint-search owner.

A separate exploratory floating-point search checked1166400 parameter/angle cases, with450248 feasible placements of W. For every tested placement, the extrema of the allowable four-disk region for B had distance less thanD from W. This diagnostic supplies search guidance. The algebraic proof supplies the mathematical justification.
