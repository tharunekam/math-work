# A circle of size C n^(7/8) forces concentration on at most three concentric circles when R≤n

There are absolute constants C and n₀ with the following property. Let h sites of an n-point planar set A lie on a circle of positive radius centered at o, and let R count its realized distances of unordered multiplicity at most n. If n≥n₀, h≥C n^(7/8), and R≤n, then every point other than possibly o lies on at most three circles centered at o. The error constants below are absolute. With one occupied positive radius R≥floor((n−1)/2)−1. With two or more positive radii, R≥max(3n/4,(n+h)/2)−O(1). With three positive radii their populations differ pairwise by O(1), and R≥n−O(1). If R>n the numerical lower bounds already hold. In particular the initial circle can contain a vanishing fraction of the sites. An equivalent form requires h/n^(7/8)→∞ along a sequence. The assertion about its center is only made under R≤n.

The proof uses the finite convex-graph estimate from Dwij Mehta's project, the radius-pair calculation, and the finite-rank argument recorded with credit in notes/cocircular-polynomial-bound.md, notes/arbitrary-cocircular-core-rare-distances.md and notes/rare-distances-by-unordered-radius-pairs.md. This note gives the two counting steps that turn the sublinear-size circle into a positive-density circle. Earlier W50 results in positive-circle-sharp.md gave liminf R/n≥1/2 under a fixed positive density assumption.

## The supply of distinct radii

Let D be the number of positive distances. Then D−R<n/2. We may assume R≤n and thus D<3n/2. For two pinned palettes with different unordered radius-pair types and respective target-ring populations u and v, the cardinality of their intersection is at most

    T(u,v)=20000 ( n^(4/3)/(uv)^(1/3) + n²/(uv) + 1 ).

The derivation in cocircular-polynomial-bound.md now has |X+U|,|Y+V|≤2(2D+1)≤8n, so P≤64n². Twelve convex graph patches times Mehta's constant 16 fit the displayed estimate. In particular the rank and the population of the pin's own circle do not enter this bound.

Write q=ceil(6n/h)≤7n/h. If there are q noncore positive radii, pick one pin from each. Their h-core spoke palettes each have ≥h/2 labels. Since the radii of the pins vary, pairwise overlaps are ≤T(h,h). Therefore D≥qh/2−q² T(h,h)/2. For h≥10⁹ n^(7/8), the loss is at most n/10, and the inequality contradicts D<3n/2. The number M of occupied positive radii is consequently at most q. The singleton center does not count as a positive radius.

## Six distinct anchor radii

Suppose M≥24. Choose the six least populated positive radii and fix a site on each. Together their rings contain at most n/4 sites. Discard additionally every remaining ring containing fewer than n/(10M) sites. This discards at most a further n/10 sites. The retained target rings contain at least 13n/20−1 sites altogether, and each has population ≥n/(10M)≥h/70.

For every target ring and each one of the six anchor pins take the spoke palette from the pin to that ring. A pin has at most two sites at each length by intersection of distinct circles, so summing cardinalities gives ≥3(13n/20−1). There are ≤6M≤42n/h palettes. Every unordered pair {anchor radius,target radius} is distinct because the two radius lists are disjoint. The total pairwise overlap is thus ≤(42n/h)² T(h/70,h/70)/2. Under the same hypothesis the loss is again at most n/10. For example, after division by n, the error is at most

    20000·42²·4900 [ n^(7/3)/h^(8/3) + n³/h⁴ + n/h² ].

Substitution h≥10⁹ n^(7/8), n≥1 gives <1/10. This crude bound also dominates the loss in the first step. It follows that D≥1.85n−3>1.5n whenever n≥9, a contradiction. Hence M≤23. At least one ring now contains ≥(n−1)/23 sites. The argument found this ring from the original specified center.

## Absolute error and rigidity

For fixed M≤23, take any two distinct unordered positive radius-pair types. The angular positions on the ≤4 defining rings, together with the largest ring, lie after normalization in a multiplicative group of bounded torsion-free rank. Indeed their quotient set has O(n) elements across a bounded number of ring pairs, each squared distance specifying at most two quotient angles. The union has ≥(n−1)/23 elements, giving bounded doubling and hence bounded rank, for instance by the weighted dimension argument in the cited notes. The Evertse–Schlickewei–Schmidt unit-equation bound and the separate elementary examination of degenerate subsums show their palettes meet in at most an absolute constant. If r²+s²=r'²+s'² and rs=r's', positivity gives r+s=r'+s', hence {r,s}={r',s'} including multiplicity. These are exactly the affine-cosine degeneracies. Remove overlaps among all radius-pair types, and the at most 23 positive distances from the center. All remaining distances are rare: for each site, the other site must be on its one specified partner circle and at its one specified distance, hence gives degree at most two. Thus D−R=O(1).

Write h₁≥⋯≥h_M for the actual populations and n'=Σh_i≥n−1. Each internal palette has ≥(h_i−1)/2 distinct positive distances. The palette between different rings i<j has ≥h_i/2, by fixing a point in j. Pairwise overlaps now cost an absolute constant. Therefore

    2R ≥ Σ_{i=1}^M (M−i+1) h_i − O(1)
       ≥ (M+1)n'/2 − O(1).

The second step is the rearrangement inequality for the two decreasing lists. When M≥4 this exceeds 2n for all sufficiently large n; hence M≤3 under R≤n. At M=3 the weighted sum is 2n'+h₁−h₃, implying h₁−h₃=O(1). At M≥2 the sum is also ≥n'+h₁, since there is at least one cross contribution of size h₁. If R>n, all the advertised numerical lower bounds are automatic, while the bound on the number of occupied radii need not hold.

This is a mathematical proof for a restricted class. There is no native Lean receipt yet for the combined theorem or new proof of the unrestricted Erdős assertion. The 5/6 exponent of Sheffer–Zahl–de Zeeuw addresses the different hypothesis D=o(n); their conclusion alone does not give the radius or rare-distance statements here.
