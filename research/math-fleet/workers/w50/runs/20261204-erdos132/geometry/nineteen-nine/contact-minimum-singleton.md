# Common-contact minimum-neighbor uniqueness

ContactMinimumSingleton.lean has six complete scalar exports. They establish contact-cone component bounds, its inner-product bound, the diameter-mate contradiction, the shared-contact reduction, the short-displacement inequalities from the induced three-matching bound, and their assembled exclusion of an additional old minimum neighbor.

Normalize the short radius to1 and put one outsider at the origin, its old mate at(t,0), and its two contacts at(-h,b) and(-h,-b). Then h²+b²=1, 0<b,4b²≤1, and D²=1+2ht+t².

For another old point W at radius t, sharing either diameter contact makes its separation from the designated mate at most t. The established strict separation of old sites excludes this. Both contact distances of W are therefore at most1, placing W in the cone hx+b|y|≤0.

Let B be a diameter mate of W, and q its distance from the outsider. The triangle inequality gives q≥D-t. The inequality2Dt<1 implies q²>D²-1. Both contact distances of B are at mostD, placing B in the same cone. Since q≤1, the cone estimate gives W·B≥t(b²-h²)>-ht. This contradicts |W-B|²=D²=1+t²+2ht.

The scalar three-matching consequence uses3D²≤4 and h²≥3/4 directly. These give h>5/6 and5t<1, then2Dt<1. It supplies both numerical inequalities needed in the proposed full H=5 exclusion.

The six exports have zero proof holes and zero custom axioms. Native compilation, coordinate-frame construction, finite-set degree counting, and the remaining graph arguments retain their explicit verification obligations.

An exploratory floating-point search checked1166400 parameter/angle cases, with450248 feasible placements of W. It found no additional old minimum neighbor with an allowable diameter mate. Independent exact algebra and finite checks are being recorded with the endpoint-search proof.
