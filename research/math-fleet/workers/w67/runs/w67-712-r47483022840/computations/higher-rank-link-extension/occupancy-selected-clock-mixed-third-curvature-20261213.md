# Mixed and third-order beta-weighted curvature (2026-12-13)

Independent W67 repeated-fibre lower strand. This improves the fixed construction, not the unrestricted extremum.

Use the nonnegative lower factors and cap J=5 of the asymmetric curvature checkpoint at 5b789fe4cf99bb663a25648336fe238c971279f6. Let G(u,z)=product_i(h_i(u)+sum_{a=1}^4 C_{i,a} z_a)^L_i. Write B_s(u) for its coefficient at multi-index s. Every B_s has nonnegative ordinary u-coefficients, hence is convex. Substitute z_a=u(1-u)^a. The old estimator retains the chord quadrature, each first-order monomial, and z_1^2. It does not retain z_1 z_2 or z_1^3.

For z_1 z_2 the beta weight is u^2(1-u)^3 with mass 1/60 and mean 3/7. For z_1^3 the weight is u^3(1-u)^3 with mass 1/140 and mean 1/2. Thus the previous *curvature expression* can be increased by

    B_{(1,1,0,0)}(3/7)/60 + B_{(3,0,0,0)}(1/2)/140.

This follows by positivity of all discarded terms and Jensen for the two beta distributions. All multiplicities and ranks are allowed. If either retained coefficient is positive at its beta mean, the underlying curvature expression improves strictly. The maximum with other valid estimators remains a lower bound (strict improvement of that maximum is not automatic).

For an incidence class at a fixed beta mean, let H=h(u), L its multiplicity. The constant, first and mixed coefficients of (H+C_1 z_1+C_2 z_2)^L are respectively H^L, L C_1 H^(L-1), L C_2 H^(L-1), L(L-1) C_1 C_2 H^(L-2), with zero terms omitted when L is too small. The mixed coefficient of the product updates as M12'=M12 b + M1 c2 + M2 c1 + M0 c12, using the old accumulators simultaneously. At u=1/2 retain ordinary z_1 coefficients to order three; the third updates as T3'=T3 b+T2 c1+T1 c11+T0 c111, where c111=binom(L,3) C_1^3 H^(L-3). No division by H is used. All arithmetic operands are nonnegative and all fixed-point operations round down. In the existing 105000-denominator combined average the new coefficients are 1750 and 750. The existing early exit discards incomplete correction products.

## Exact replay
Read the six pinned inputs from 5b789fe4cf99bb663a25648336fe238c971279f6, parse the final JSON fenced blocks of the first two, and use JSON.parse on the next two. Call mixedThirdReplay(baseSource,prior,prev,local,baseline) with the fifth input as baseSource. This replay is the previous asymmetric wrapper with the additional mixed and third-order patches. Both runs reproduce the old five-node counts and original selected savings, compare the new saving against the pinned asymmetric saving, and verify exact lower-floor and numerator differences. No new repair enumeration or new construction parameter optimization.

* d(20,14) >= 999165554031112847245985768693/10^30, gain 8761720104474/10^30, q=277.
* d(19,14) >= 997680192473585119086309035306/10^30, gain 13850983470511/10^30, q=246.

The result is a rigorous analytical lower-estimator refinement and an exact directed replay within the existing construction. It is not a Lean proof of the full density bound or an exact root solution. The active asymmetric repair request is intentionally preserved.
