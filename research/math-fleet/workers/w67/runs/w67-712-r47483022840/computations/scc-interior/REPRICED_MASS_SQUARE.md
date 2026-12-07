# Repriced fourth moments force a part above 20/9

In any finite positive support-minimal stationary counterexample to the coefficient-eight mixed square-cover inequality at threshold one, the larger part has mass strictly greater than 20/9. If the smaller part has mass at most 21/10, the larger part has mass strictly greater than 56/25. In particular in the three-mark model, B>56/25, since A≤21/10. These are unconditional and three-mark-conditional bounds within the stationary reduction.

Use the definitions and identities of MASS_SQUARE_ELEVEN_FIFTHS.md, writing A≥B. The comparison with BOTH_PARTS_AT_MOST_TWO.md gives A≥2. In either test suppose A≤56/25. From T=(A−1)(B−1)−1+Z≥0 and Z<1/2, B≥1+(1−Z)/(A−1)>1+25/62>7/5. Set λ=16/25 and η=5/3 in the earlier Young and opposing-excess estimates. For s=A,B put ℓ(s)=1−Z+(s−1)Z/(3s). The earlier argument has L_s≥ℓ(s). Since s/ℓ(s) increases and ℓ(s)≥1/2+(s−1)/(6s), we have for either side

    8L_s/[s(other−1)] ≥ 8[1/2+(A−1)/(6A)]/[A(A−1)] > 5/3.

For the last step, [1/2+(A−1)/(6A)]/A decreases for A≥2 and the factor 1/(A−1) also decreases; direct substitution A=56/25 gives the strict inequality. Also 2s/(s−1)>2>η. Thus the common opposing-excess coefficient η is valid in both row estimates.

With d=D/Z and T as above, put

    K=2−[1+(1/B−1/A)/3]Z+T/A,
    c=(16+9A)/25,   h=(1152/625)(A−1)[1/(2B)+A/(8ℓ(A))].

Interpolation gives the same inequality 8Q≤c(2Z−3D)+6λ(J_A+J_B). Absorbing each positive-source term by Young as in the original proof gives the common coefficient h; 9λ²/2=1152/625. Completing the excess square with η=5/3 gives costs +ηZ²/[18(2−η)]=5Z²/18 and −ηT²/4=−5T²/12. Consequently the necessary scalar inequality is

    0 ≤ 2Zc+B(A−1)T−K²−(T−Z)²/2−5T²/12+5Z²/18
        + Z{[h−(2A+48)/25+2K/B]d−[h+Z/B²]d²}.

Indeed the linear d coefficient contains A−3c=−(2A+48)/25. The lower bound K−Zd/B for L_A+L_B stays positive for B≥7/5, A≥B, Z≤1/2, d≤2/3, using the same lower bound as in the previous certificate.

The replay uses signed reduced BigInt fractions throughout. It substitutes an upper bound for h in h d(1−d) before bounding the linear and quadratic coefficients separately. The new decreasing coefficient −(2A+48)/25 is evaluated at the LOWER endpoint for A when taking an upper bound. Each leaf maximizes a concave quadratic on 0≤d≤2/3 at its clipped rational vertex. The first domain 2≤A≤20/9, 7/5≤B≤20/9 has 578 checked leaves (10 empty), maximum depth 30. The second domain 2≤A≤56/25, 7/5≤B≤21/10 has 272 checked leaves, maximum depth 23. The verifier discards only B>A or T<0 and requires a strict negative upper bound on each nonempty leaf.

Run `node verify_repriced_mass_square.mjs` and compare with repriced_mass_square_receipt.json. The two complete certified subdivision strings are embedded in the verifier. The output records exact minimum rational gaps. This is an exact rational proof of the finite coefficient inequalities in the analytical reduction.
