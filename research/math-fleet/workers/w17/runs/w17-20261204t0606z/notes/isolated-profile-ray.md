# Continuous regions from isolated vertices of exact profiles

Scope: a sufficient region only. This does not establish global coverage of the remaining w17 target.

Let p be any nonnegative allocation of mass 1/2 with ordered edge energy Q(p) <= 1/25. Suppose j is isolated in its support: every graph neighbor of j has p_v = 0. For capacities w, require

- p_j < 1/2;
- p_j <= w_j <= 1/2;
- p_v*(1/2 - w_j) <= (1/2 - p_j)*w_v for each v != j.

Set a = (1/2 - w_j)/(1/2 - p_j), f_j = w_j, and f_v = a*p_v otherwise. Then 0 <= a <= 1, 0 <= f <= w, sum f = 1/2, and Q(f) = a^2 Q(p) <= 1/25. The verified half_to_mask theorem supplies the exact ordinary mask-and-pivot witness.

Every original coordinatewise cell w >= p satisfies the new affine capacities, so this is a continuous enlargement of the fixed profile cell. The argument requires isolation of the chosen coordinate in the seed support, not any particular graph on the other support vertices.

For the exact seed
c = [0,0,0,0,61,0,0,32,67,100,0,187,0,53,0,0],
p=c/1000, sum c=500, ordered integer energy=39998.
The support outside j=11 is C5 4-7-13-8-9-4. The new cell is

187 <= 1000*w11 <= 500,
626*w4  + 122*w11 >= 61,
626*w7  +  64*w11 >= 32,
626*w8  + 134*w11 >= 67,
626*w9  + 200*w11 >= 100,
626*w13 + 106*w11 >= 53.

Under nonnegative weights, the zero seed coordinates require no extra guards.
The generic integer lemma uses denominator 1000 and accepts these affine guards without division.

Lean draft appendix: 93f31ca2629b2e44bff092fea9e1d709d0a499fd.
Standalone with the already accepted rounding/profile source: 55d1f333c84095ea11902330b96b70794a6fa0c9.
New theorem names in MathFleetNatProfiles:
fractional_half_of_isolated_profile,
sparse_mask_of_isolated_profile,
sparse_mask_of_isolated_nat_profile.

Status at creation: mathematical derivation complete; new Lean declarations pending kernel check. No custom axioms or placeholders are present.
