# Rational five-node joint selected-clock quadrature with exact second and fourth moments

Retain the established lower construction and common quarter-cell partition. On a cell let P(u)=product_i (a_i+(b_i-a_i)u)^L_i with nonnegative ordered directed endpoints and integer L_i>=0. Set x=2u-1. P((1+x)/2) has nonnegative coefficients. Uniform integration and any symmetric probability quadrature annihilate odd powers.

Use nodes u=1/12, 1/3, 1/2, 2/3, 11/12 with weights 352,425,196,425,352 divided by 1750. For j>=1 its even x-moment is M_j=(425*4^j+352*25^j)/(875*36^j); M_0=1. Uniform U_j=1/(2j+1). Direct rational arithmetic gives M_1=1/3 and M_2=1/5. Since M_(j+1)<=25/36*M_j, for j>=2 the ratio multiplier (25/36)*(2j+3)/(2j+1)<=35/36<1. Thus M_j<=U_j for every j. This proves the lower integral quadrature for arbitrary rank and multiplicity.

The old refined four-node rule has V_0=1 and V_j=(5437*4624^j+6983*484^j)/(12420*6889^j). We have M_1=V_1, M_2>=V_2 (strict). At j=3 even the new outer term (352/875)*(25/36)^3 exceeds V_3; their difference is 7172707315399/3336753450604014. The old moments satisfy V_(j+1)<=4624/6889*V_j, and 25/36>4624/6889. Inductively the new outer term alone dominates V_j for every j>=3. All odd moments vanish, so the new quadrature dominates the previous rule in exact arithmetic on every such chord polynomial.

Apply this on the same four subcells as in the prior replay; multiply local estimates by actual lengths, ignore zero-length cells, use upward power rounding for nonrequest factors and downward rounding for chord interpolation, powers, products and averages. Retain maximum with previous valid estimates to avoid rounding-order assumptions. Early exit includes the new node products. No alteration of probability arrays, repair orbits, priorities or fibre counts.

Replay inputs are pinned in the JSON receipt; parse last JSON fenced block of the two markdown inputs, select the prior row and call replay(prior,prev,local,[off]). The exact integer floor and strict gain checks were performed independently on the output; 201 positive even moment indices checked. Numerical gains are small, not an unrestricted extremal solution.
