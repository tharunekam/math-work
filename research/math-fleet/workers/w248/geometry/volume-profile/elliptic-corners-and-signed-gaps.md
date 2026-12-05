# Smoothing tile corners gives strict signed comparisons at gaps 21 and 25

For **every** original modulus n≥2, if X occupies a fraction x≤1/2 of the signed SL₂(ℤ/n) group, its exterior vertex boundary occupies a fraction

    y ≥ x(0.13505−0.15085x).

For the first median a of the distance distribution, every pair of occupied ranks i<j≤a at distance at least 21 is strictly increasing. Every pair a≤i<j at distance at least 25 is strictly decreasing. Thus all modes occur between a−20 and a+24. A failure of original adjacent unimodality, if present, has a witness on at most 45 consecutive ranks. The median sphere has at least (477/16000)|G| elements. The first median, **every** fixed quantile, and **every** mode are at most (7.481+o(1))log n; the signed diameter is at most (14.962+o(1))log n. The fraction of actual premedian comparisons that rise is at least 3/(7.481 log φ)−o(1)>0.8333−o(1).

The surface input is the normalized two-sided collar inequality P≥0.430 A p(1−p) from two-sided-spectral-collar.md. The second ingredient here is a local shortening at the order-three vertices of the modular tessellation. Areas are measured per tile, with V=π/3.

## Pairing the side incidences at a modular vertex

Use the exterior-vertex rounding and the Y=6 geodesic cusp caps of cusp-run-profile.md. The rounded projective vertex set has density u∈[p,p+e]; write s,t for its exposed rotation and translation sides divided by the number of projective tiles, with s+t≤e. Write a₀ for the area fraction of its capped surface union. Its original perimeter per tile is at most S₀s+Lt+t asinh(u/(6t)), with S₀=log 3 and L=log(12/√3). The original area bound a₀≥u−(e/V)atan(u/(6e)) also holds.

Take disks of radius b=log(8/5) about the order-three vertices. Their interiors are disjoint: each such center lies in a distinct Farey ideal triangle, whose inradius is log √3 (the distance of (1/2,√3/2) to the geodesic x=0). The disks fit inside these triangles even on the congruence surface, and are away from the cusp cap at height six. The principal surfaces are torsion-free for n≥2; the covering does not change this local count. Each disk is divided into six sectors of angle π/3, with the three rotation and three translation radii alternating. The boundary of the old region there consists of radial intervals separating occupied and unoccupied sectors, possibly touching only at the center. Pair these transitions round each run of the minority color; either color may be chosen in a tie. Every paired angle is π/3, 2π/3, or π. Replace the two radii inside the disk by the chord of the paired angle, adding or deleting the enclosed triangle according to the color. The minority sectors are disjoint in their interiors; the resulting modifications introduce no crossing chords. Straight angles change nothing.

A nonstraight chord has length at most 2 asinh((√3/2)sinh b) by the hyperbolic cosine rule. The area changed is at most (sinh b)²/2. For the latter claim, in the unit Poincaré disk centered at the vertex, the triangle endpoints have Euclidean radii r=tanh(b/2). The connecting geodesic bends toward the origin from the Euclidean straight chord, so the hyperbolic triangle lies in the Euclidean radial triangle. This also follows by radial projection from the Klein disk, whose hyperbolic straight segment corresponds to the inward-bending Poincaré geodesic. Its Euclidean area is ≤r²/2 and the metric area density is ≤4/(1−r²)² throughout. Since u↦u(1−u) is 1-Lipschitz on [0,1], the improvement in perimeter after accounting for all possible normalized-area change in the 0.430 surface inequality is at least

    2b−2 asinh((√3/2)sinh b)−0.430 (sinh b)²/2 > 0.065

per nonstraight pair. The integer checker uses sinh b=39/80 and the first positive term of the atanh series for the lower log ratio.

There are t translation radial incidences per tile in total (one finite end for each exposed translation side) and 2s rotation incidences (two finite ends for each rotation side). Opposite radii in a six-sector disk have different types. Hence at least (t−2s)_+/2 pairs are nonstraight per tile: every excess pair of translation incidences has this property. Apply the surface bound to the smoothed region and compare its area to the old a₀ by the Lipschitz estimate. We obtain

    0.430 V a₀(1−a₀) ≤ S₀s+Lt+t asinh(u/(6t))−0.065(t−2s)_+/2
                       ≤ e[L−0.0325+asinh(u/(6e))].

For the second inequality use L−S₀>1.5·0.065 when t≥2s or t<2s separately, and monotonicity of t asinh(u/(6t)). Zero translation sides follow by the continuous limit. This argument retains the old area interval while improving the effective edge-length coefficient.

## Projective profile and both signed fibers

The same normalized area/perimeter contradiction as in cusp-run-profile.md, now with the displayed constants, gives for 0≤p≤0.53

    e ≥ p min{0.1354−0.150p, 0.1468−0.173p}.

The checker covers 2,120 area intervals and 128 possible rounding-fraction intervals; the surface lower bound exceeds the trial perimeter upper bound by at least 0.000211622 in the comparison after division by p. It rounds all transcendental quantities outwards on the 10⁻⁹ grid. For projected density zero the claim is immediate.

For a signed set of density x, its full and nonempty fibers have projective densities x−s₁,x+s₁ with s₁≤y, and their two exterior densities sum to at most 2y. Suppose y<xR(x) for R(x)=0.13505−0.15085x. The larger density is ≤x(1+R(x))<0.53. Write the projective bound as p(0.1354−0.150p)−p(0.023p−0.0114)_+. The subtracted functions p² and p(0.023p−0.0114)_+ are convex, so the lower bound on the mean of the two projected exteriors is smallest at the largest permitted imbalance, s₁=xR(x). There the smaller endpoint is ≤0.5(1−R(0.5))<0.0114/0.023 and has zero hinge. After division by x the resulting bound exceeds R(x) by at least

    0.00035+0.00085x−0.150 xR(x)²−(1+R(x))(0.023 x(1+R(x))−0.0114)_+/2.

Exact interval arithmetic on 5,000 bins gives a strictly positive margin of at least 0.000091779. This proves the signed assertion.

## Individual ranks, quantiles and the diameter

The half-density relative boundary rate is 0.059625. The inverse iteration of Φ(x)=x(1+R(x)) from 1/2, as in the prior circle-average proof, yields exact transfer factors K_t. The checker proves K₂₀·606/233>1, K₂₂·2311/1156>1, and 2424K_(i+9)>g_∞(i) for i=0,…,10. For n≥67 use the injected radius-11 signed ball and the signed Fibonacci predecessor bounds from the prior proof. Applying twenty forward ball steps compares each pair up to the median separated by at least 21, and applying twenty-two backward tail steps after including two predecessor spheres compares each pair after the median separated by at least 25. The exact signed BFS independently verifies these comparisons at every n=2,…,66. The bounded mode interval and the maximum plateau-valley witness of 21+25−1=45 ranks follow by the preceding finite-window argument. The median lower bound uses the larger of its two strict sides and monotonic decrease of xR(x) near half, giving R(1/2)/2=477/16000.

For x≤1/10000, log(1+R(x))>0.12665, with a rational Taylor certificate. Reapply transfer-operator-median.md to this new z. At C=7.481 use rational A=1.6249529 and B=0.0752000; the positive 96-digit transfer operator exceeds the supplied shape by at least 40,474 parts per billion. Independent 100,000-digit blocks give the asserted signed median and therefore the mode, quantile and diameter bounds. At C=7.477 the full unlimited-digit upper operator instead lies below its second shape by at least 96,966 parts per billion, bracketing the limit of this particular stationary-seed optimization with the new sparse rate. The claimed premedian fraction follows from the positive median mass and the sharp upper growth ratio as before. Consecutive-rank unimodality for every modulus remains open.
