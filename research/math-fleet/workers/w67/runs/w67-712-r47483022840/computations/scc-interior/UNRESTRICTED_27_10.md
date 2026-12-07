# A finite stationary counterexample has a part of mass greater than 27/10

Normalize to threshold one and missing-face coefficient eight. In every finite positive support-minimal stationary violating model, its part masses satisfy max(A,B)>27/10. This strengthens the unconditional support-size endpoint 8/3 for this stationary problem. The registered Turán-density theorem remains open.

Order A≥B. UNRESTRICTED_EIGHT_THIRDS.md reduces the proof to 8/3≤A≤27/10. The Euler inequality (A−1)(B−1)>1/2 gives B>129/100 there. Both masses are at most three, so STATIONARY_RESOURCE_PERCENT.md gives the floors ω_A=(B−1)/100≤W_A and ω_B=(A−1)/100≤W_B. Use the five coordinates A,B,Z,r=Z_A/Z,t=T_A/(T_A+T_B) of SEPARATED_RESOURCE_STRIPS.md. At a genuine model its signed score (upper bound on 8Q minus lower bound on 8Q) must be nonnegative.

## Combining the two endpoint projections

Use residual projection slope δ and excess slope ξ, with row weights w,1−w, as in EXCESS_PAIR_PROJECTION.md. The outstanding positive completion price is q=6(λ−δ−ξ)≥0. The term beyond the old residual covariance is −3ξ times

    G_e + (A−2)W_A + (B−2)W_B + 2T_B X_A/B + 2T_A X_B/A,
    G_e=2T_A T_B+(A−2)T_A[(T_A−Z_A)/A−(B−1)]
        +(B−2)T_B[(T_B−Z_B)/B−(A−1)]−2T_A Z_B/A−2T_B Z_A/B.

Here X_A=D_A−W_A and similarly in B. The extra variance allowance in A is 9[ξ²(AE_A−T_A²)−2δξZ_A T_A]/(8w), with E_A=(B−1)T_A−W_A. Add its swapped version. These are the terms given by the two-regressor covariance identity after separating the outgoing J price. Subsequent J estimates only require its coefficient to be nonnegative.

## Gini and shared completion prices

Apply GINI_SQUARE_COVER.md and SURVIVAL_PAIR_PROJECTION.md. Each part gives a lower estimate for its minimum pure-cover cost C_A using H=B−1 and any valid positive residual cap R. On the current box take R=min(5/6,3/8+4 max(Z_B)/3). With m_a=8M_AAB,m_b=8M_ABB and price s_A≥0, put

    g_A=A³m_b/16+s_A²−s_A[2 lower(C_A)−m_a/4].

The pure-conversion inequality gives g_A≥0 and likewise g_B≥0. Add k_Ag_A+k_Bg_B for nonnegative certificate prices. If z_A≤k_A A²/16 and z_B≤k_B B²/16 are nonnegative, the coupled source-residual estimate permits the additional correction

    −z_A m_b−z_B m_a + max(z_A,z_B)[6Z_A Z_B−3(D_A²/Z_A+D_B²/Z_B)].

The resulting score must still be nonnegative because the shared completion upper bounds sum at those prices as in SURVIVAL_PAIR_PROJECTION.md. The correction need not be negative at all points. Set z_A=min(z,k_A min(A)²/16) and similarly for B, with a common price z≥0. An optional ν≥0 also multiplies 2Z_A Z_B−D_A²/Z_A−D_B²/Z_B, nonnegative by the third residual moment. Each price row lists w,λ,δ,u_A,u_B,k_A,k_B,s_A,s_B,ξ,ν,z, all in hundredths.

## Rational rectangle certificate

In a single part, the resulting score is pD+qW−cD²−eW²+bDW plus its outer constant. SEPARATED_RESOURCE_STRIPS.md gives a containing rectangle for D,W. A maximum lies at a corner, a quadratic edge vertex on that edge, or an interior stationary point. A strict interior maximum requires c>0 and 4ce−b²>0. In a singular direction an interior maximum extends to a boundary. These alternatives permit exact comparison throughout, even when a coefficient of the surrounding affine upper estimate changes sign.

Enclose each coefficient as a five-variable affine function with a signed interval remainder. At a fixed D,W add each remainder in the direction increasing its contribution, since D,W≥0. The resulting affine expression attains its largest value at an outer corner; compare all 32. At every corner maximize the two part rectangles independently. Preparatory arithmetic uses reduced fractions. The affine verifier uses BigInt fixed point scaled by 2^64, rounds each remainder outward, and evaluates all rectangle extrema by rational numerator comparison. The second leaf rule is the all-fifteen rational row check in verified source 6b0ce44466e0fccb2b6855f711fd1b2bf1c2c7aa; the verifier tries the fifteen price tuples directly. Floating values are unnecessary to replay any leaf.

Run `node verify_unrestricted_27_10.mjs` beside stationary_rectangle_verifier.mjs and unrestricted_27_10_certificates.json. The seven rectangles exhaust the ordered slab with all Z∈[0,1/2], r∈[1/3,2/3], t∈[0,1]. The final replay accounts for 20,659 nodes and 10,333 strict leaves: 4,534 rational row leaves and 5,799 new rectangle leaves. Maximum depth is 19. The largest new outward upper is −78163864809626/2^64. The receipt gives all rows. Earlier discovery forests are unnecessary to reproduce this proof.
