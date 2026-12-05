# Closing cusp runs by geodesics improves full signed expansion and the unimodality window

For every original SL₂(ℤ/nℤ) and every signed vertex set of density x≤1/2, its exterior vertex boundary has density

    y ≥ x(0.1237−0.1392x).

Thus every pair of true signed ranks on or before the first median a separated by at least 24 is strictly increasing. Every pair on or after a separated by at least 28 is strictly decreasing. All modes lie between a−23 and a+27; an adjacent unimodality failure has a witness occupying at most 51 consecutive original ranks. The median sphere contains at least 541N/20000 elements. These constants hold for every modulus. The profile also strengthens the original logarithmic bounds to

    a, every fixed quantile, every mode ≤ (7.6254+o(1)) log n,
    diameter ≤ (15.2508+o(1)) log n.

The improvement comes from closing each partially occupied translation cycle along an actual hyperbolic geodesic. All the boundary counts in the displayed profile use the original signed generators.

## An area and perimeter estimate on the projective surface

Use the principal modular surface tiled by the projective quotient Q, with one tile of area V=π/3 per element. The circle-average proof at fc0f75a225a87945e068b92cf4285af1b7accaaf gives, for a surface region of area fraction a and ordinary (unnormalized) perimeter P,

    P/|Q| ≥ 2hV a(1−a),   h=407/2000.

See circle-average-and-logarithmic-radius.md for the spectral multiplier, the continuous-spectrum bound and its exact numerical proof. For the standard tiles the S side has length S₀=log 3 and the two T sides below cusp height Y=6 have length L=log(2Y/√3)>S₀. At this height the cusp strips are disjoint except for their identified sides. The matrices s,t,t⁻¹ label precisely these three sides.

Start from a projective set of density p, with exterior vertex density e. Add each exterior vertex having at least two of its three marked sides facing the set. The resulting set has density u with p≤u≤p+e. Its total number of exposed sides, *irrespective of their lengths*, is at most e|Q|: each exterior vertex's original charge is the number of facing sides, and adding it replaces that by at most the complementary number. Edges between simultaneously added vertices only reduce the bound. Multiplicities of sides are retained even when the two translation neighbors coincide at n=2. Write t|Q| for the number of remaining exposed T sides and s|Q| for the exposed S sides, so s+t≤e.

Look separately at each T cycle in the rounded set. In an unoccupied cusp include nothing; at a completely occupied cusp include its entire finite-area cusp. Otherwise each maximal run of r consecutive selected tiles occupies an interval of width r along the line at height Y. Include the part of its vertical strip lying below the hyperbolic geodesic joining the two interval endpoints at height Y. This completes the truncated tiles by a curved cap. In coordinates 0≤z≤r its top height is sqrt(Y²+z(r−z)). It lies above the cutoff and within the selected strip. The total number of such runs is t|Q|/2; this holds on a cycle at any modulus. Their total integer length is at most u|Q|.

Each geodesic cap contributes boundary length 2 asinh(r/(2Y)). The area omitted from the full cusp strip above that geodesic is ∫₀ʳ dz/sqrt(Y²+z(r−z))=2 atan(r/(2Y)). There is no omitted area on a full cusp. Both functions are increasing and concave in r≥0. Jensen's inequality therefore gives a completed surface region with

    P/|Q| ≤ S₀s+Lt+t asinh(u/(Yt)) ≤ e[L+asinh(u/(Ye))],
    u−(e/V)atan(u/(Ye)) ≤ a ≤ u.

For either function t f(u/(Yt)) increases with t by concavity and f(0)=0. This gives both replacements of t by e and covers t=0 by continuity. The bounds are geometric area and perimeter inequalities; cancellation where boundaries meet can only improve the perimeter bound. Complete cusp ends have finite area and no cap boundary, and can alternatively be truncated at a height tending to infinity.

## Projective and signed vertex profiles

For all 0≤p≤0.53 the preceding inequalities force

    e ≥ pR(p),     R(p)=0.124−0.139p.

For p>0 suppose e≤pR(p). Set v=u/p, so 1≤v≤1+R(p). Increasing the trial relative boundary e/p to E=R(p) can only increase the perimeter upper bound and widen the admissible area interval. Write t₀=v−E atan(v/(6E))/V. Strict inconsistency is certified by

    E[L+asinh(v/(6E))] <
       2hV min{t₀(1−pt₀), v(1−pv)}.

The minimum over the interval of possible normalized areas occurs at an endpoint by concavity. In cusp-run-profile.cjs divide p∈[0,0.53] into 1,060 intervals and (v−1)/E∈[0,1] into 64. Arithmetic on the 10⁹ grid uses outward rounding. The upper asinh values use an integer square-root enclosure followed by the positive atanh series for the logarithm; upper atan uses π/4+atan((z−1)/(z+1)) and an alternating series at nonnegative argument. Machin's identity and alternating rational series check the two bounds on π. On every one of the 67,840 rectangles the lower bound for the right side exceeds the upper bound for the left by at least 0.001610142. At p=0 the profile is immediate.

For the signed subset let F,P denote projective fibers completely occupied or meeting it, and let s be the number of singly occupied fibers divided by the signed group order. Their projective densities are x−s and x+s. The projection argument in volume-profile-and-strict-ranks.md gives s≤y and the sum of their exterior densities at most 2y. If the proposed signed bound already holds there is nothing to show. Otherwise x+s≤x+x(0.1237−0.1392x)≤0.52705 on the entire half interval, so both projective bounds apply. Averaging them gives

    y ≥ x(0.124−0.139x)−0.139s² ≥ x(0.124−0.139x)−0.139y².

The asserted signed profile follows because on 0≤x≤1/2

    0.0003+0.0002x−0.139x(0.1237−0.1392x)² > 0.

Outward rational bounds on 1,000 intervals give margin ≥0.000074691 for this last inequality. For n=2 the signed graph is already projective.

## Transfer to actual sphere comparisons

Let R_s(x)=0.1237−0.1392x; R_s(1/2)=541/10000. The established transfer in circle-average-and-logarithmic-radius.md uses the increasing map Φ(x)=x(1+R_s(x)). If a sequence of t growing ball (or backward superlevel) steps ends at volume at most 1/2, each preceding volume is bounded by the corresponding inverse iterate of Φ on 1/2. Rounding those iterates upward on the 10⁻⁹ grid gives u₁,…,u_t. A lower bound for the final boundary divided by the volume t steps earlier is K_t=R_s(1/2)∏(1+R_s(u_j)). Exact arithmetic yields K₂₃·606/233>1 and K₂₅·2311/1156>1.

For n≥67 the signed integral ball of radius 11 injects, has 2,424 points, and B_i≥(606/233)g_i thereafter by the sharp adjacent Fibonacci ratio. A gap of 24 before the median now suffices. For i≤10 use 2424 K_(i+12)>g_i from the same exact certificate. On the upper side the sharp consecutive ratio gives T_(j−2)≥[1+21/34+(21/34)²]g_j=(2311/1156)g_j at the relevant radii. Twenty-five backward volume steps go to T_(i+1) for gap 28; its exterior is contained in sphere i. Larger gaps follow by containment. For n=2,…,66 the program verifies the claimed strict comparisons directly on the exact signed distance layers. The median sphere lower bound follows by applying the profile to the larger of its two strict sides, of density between (1−g_a/N)/2 and 1/2. If g_a/N<541/20000, the function xR_s(x) decreases on that interval and is at least (1/2)R_s(1/2), a contradiction. A local-minimum plateau that straddles the median can extend at most 23 positions toward the start and 27 toward the end counting its strict flanks. A plateau entirely to one side has the corresponding one-sided bound. Thus the maximum witness length is 51.

Finally use the biased digit ball of 8afdc90745b5f8f4b148d4b113022cb859d0e2a3. At radius c log n with c=6.5316 its volume exponent is at least c·0.439778743. Until a ball reaches density 1/10000 its new growth factor is ≥1.12368608, whose logarithm exceeds 0.11661 by the rational Taylor check. The remaining number of steps to the first median is bounded. Thus c+(3−c·0.439778743)/0.11661<7.6254 is a valid limiting upper coefficient. Median-to-quantile and median-to-mode offsets are bounded, and the diameter bound follows from intersection of two balls larger than half. At least (0.8175−o(1)) of the actual premedian comparisons now rise strictly. Full adjacent unimodality remains open.