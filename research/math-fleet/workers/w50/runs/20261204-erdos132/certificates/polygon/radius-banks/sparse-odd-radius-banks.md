# Distinct distances on sparse independently rotated odd polygons

Let A be a set of n different planar sites. Apart from an optional center it occupies k positive concentric circles with distinct radii. Each circle's sites lie in an arbitrary rotation of some regular odd polygon on that circle. The orders and phases may differ and the occupied subsets can be sparse. Let c be 0 or 1 according as the center is absent or present, and let h_i be the positive ring populations in nondecreasing order. Put b=k(k+1)/2 and n₊=n−c. A realized distance is rare when it has at most n unordered occurrences.

For every unordered ring pair, including each ring paired with itself, form the set of distances from that pair. Omit self-pairs of sites. Write T for the sum of the b individual set cardinalities, D for the number of distinct distances in the entire configuration, and R for the global rare count. Then

    2T ≥ Σ_{i=1}^k i h_i − k ≥ (k+1)n₊/2 − k,
    R ≥ T − 16 binom(b,2) − c k,
    D (T+16 binom(b,2)) ≥ T²,
    R ≥ D − n(n−1)/(2(n+1)).

In particular R ≥ (k+1)(n−c)/4 − k/2 − 16 binom(b,2) − c k. The coefficient (k+1)/4 is asymptotically attainable on full aligned regular odd polygons of common order, including when k=o(n^(1/3)). If k→∞ and k=o(√n), then R/n→∞. The earlier W50 bounded-ring work and elementary consecutive-gap argument obtained this leading coefficient for fixed general concentric rings with a sublinear error. The estimates here exploit the odd torsion of each individual ring, allow growing k, and give explicit finite errors with arbitrary independent phases.

## Two arbitrary ring pairs

Choose a common positive odd multiple m of all polygon orders, increasing it if needed to have m>2. Write H for its group of m-th roots in the complex plane. Rotating both endpoints of a pair is an isometry. Hence all distances in the pair of grids uH,vH are values |u−vx|, x∈H. Distinct relative phases in different ring pairs remain independent in u,v. To compare two pairs, let r,s,R,S denote the positive moduli of u,v,U,V. On H×H the equality |u−vx|=|U−Vy| is equivalent to

    a+b x+c/x+e y+h/y = 0,

where a=r²+s²−R²−S², b=−conj(u)v, c=−u conj(v), e=conj(U)V, and h=U conj(V). In particular bc=r²s² and eh=R²S². The two unordered pairs of radii agree precisely when a=0 and bc=eh: their squared entries would have the same sum and product. Consequently two different ring pairs have at most eight ordered matching offsets. Every shared distance has at least one such ordered pair and different distances give disjoint witnesses. This bounds the overlap of the actual finite distance sets by eight.

When a≠0 this is the W50 eight-point diamond argument, stated for arbitrary complex coefficients. If a=0 and bc≠eh, let X=x²,Y=y². Squaring b x+c/x=−e y−h/y gives the inhomogeneous diamond

    2(bc−eh)+b²X+c²/X−e²Y−h²/Y=0.

All five coefficients are nonzero. Squaring is injective on H because m is odd. The same eight-point bound already suffices. The sharper four in the next section is independent of the counting estimates above.

## Four in the balanced case

The doubling Galois automorphism of Q(H) acts semilinearly on C by acting on coefficients relative to a Q(H)-basis of C. Applying that injective additive map to the original homogeneous equation gives a second homogeneous diamond in X,Y, again with nonzero side coefficients. The two equations are linearly independent because exactly one has nonzero constant.

Here is the four-point intersection bound. In the inhomogeneous equation write L=a+bx+c/x, R=ey, S=h/y, and d=eh. Thus R+S=−L and RS=d. Write the independent homogeneous equation D+λR+μS=0, where D=Bx+C/x and λ≠0. If λ=μ, then D−λL is a nonzero Laurent polynomial of width at most two, because its constant is −λa. Each of the two possible x values allows at most two y. If λ≠μ, both R and S are uniquely determined by x. With J=2D−(λ+μ)L, one has J=−(λ−μ)(R−S) and

    J²−(λ−μ)²(L²−4d)=0.

The Laurent polynomial has width at most four and is nonzero. For w²=d, the two quadratics x(L±2w) have no common zero, and at least one has two simple zeros because their discriminants differ by 8aw≠0. Thus L²−4d has a simple zero and is not a rational square. Clearing denominators gives at most four first coordinates and hence four ordered pairs.

Four is sharp on pentagonal grids. Take one pair with r=s=1, the other with R²+S²=2 and RS=t=(3−√5)/2. For example take R=(√(2+2t)+√(2−2t))/2 and S=(√(2+2t)−√(2−2t))/2. Both are positive and t<1. Negate the second bank's phase. For a primitive root ζ=exp(2πi/5), at x=ζ^{±1} its trace is (√5−1)/2, while at y=ζ^{±2} its trace is −(√5+1)/2. They satisfy x+x⁻¹=−t(y+y⁻¹). Thus the four independent sign choices give four actual coincidences with unequal unordered radii and equal squared-radius sum.

## Count actual edges and global rarity

Fix one site on ring i. Any positive circle centered there meets ring j in at most two points, because its center differs from the common center. The exception of a zero distance contributes no cross pairs between distinct radii. A cross pair of rings therefore has at least max(h_i,h_j)/2 distinct distances, and each distance has at most 2 min(h_i,h_j)≤n unordered occurrences in that pair. For a ring paired with itself the bounds are (h_i−1)/2 distinct distances and h_i unordered occurrences of any one distance by summing the per-site bound and dividing by two. The lower bounds give 2T≥Σ i h_i−k. The population-order inequality follows from

    2Σ i h_i−(k+1)Σ h_i = Σ_{i<j}(h_j−h_i) ≥ 0.

For a realized length d let t_d count the ring pairs in which it occurs. Summed over all ring-pair distances,

    Σ t_d=T,
    Σ binom(t_d,2)≤8 binom(b,2).

A distance with t_d=1 is globally rare unless an edge incident to the center also has that length; at most ck such lengths are removed. For integers t≥2, t≤2 binom(t,2). This proves the rare count. Cauchy–Schwarz gives T²≤DΣ t_d²≤D(T+16 binom(b,2)). Finally each globally frequent length costs at least n+1 edges among n(n−1)/2, giving the displayed D−R inequality.

For growing k, the Cauchy lower bound is increasing as a function of T and gives D ≳ min(kn,n²/k²) uniformly once n is large. Dividing by n shows divergence if both k and n/k² tend to infinity. For the leading coefficient take k full aligned regular odd polygons each with q vertices. Every ring pair then contributes at most (q+1)/2 labels, while n=kq. With k³=o(n), the two finite bounds squeeze R/((k+1)n) to 1/4. No angular alignment was used in the lower bounds.

## Reproduction and verification

The adjacent exact finite replay uses integer coefficients for the real and imaginary Gaussian components over Z[ζ_m], reduced modulo Φ_m. For odd m, Q(i) is linearly disjoint from Q(ζ_m) since Q(ζ_m,i)=Q(ζ_{4m}) has twice the degree. All measured squared distances are compared exactly. The replay checks every unordered pair in its finite configurations, both coincidence caps, the bank count, and the incidence moment. Those calculations test finite instances. The general proof above is conventional. The adjacent Lean sources contain candidate general geometric theorems; downstream stock acceptance must be supported by its own raw compiler receipt.

The earlier eight-point argument extends the W50 root worker's cyclotomic doubling observation; W50 formal-next and open-frontier obtained its projected elimination independently. The growing-ring estimates build on the root and open-frontier bounded-ring work and the W50 root worker's recent ring-pair comparison.
