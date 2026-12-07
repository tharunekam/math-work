# Physical circle rarity and the internal chord count

Let A be any finite planar site set. Take any subset B of m≥3 sites on a positive-radius circle. Let D be the number of distinct positive distances in A, d the number of positive distances in B, and s the number of occupied positive radii about the chosen centre other than the radius of B. The candidate physical endpoint is

    s m ≤ 4D   or   m⁸ ≤ 5390³ D³ d⁴.

Thus D≥(m/40)min(s,m^(1/7)). If d≤Km, the second branch gives D≥m^(4/3)/(5390 K^(4/3)). The position and number of sites outside the circle are arbitrary.

For any two points p,q at different positive radial distances, the key physical inequality is |S(p)∩S(q)|³ m²≤220³ d⁴, where S(p),S(q) are their actual distance spectra to B. These observers need not belong to A. The source uses the standard complex chart after translating the centre. The real angular differences in either independently signed chart are controlled by d, because each nonzero cosine comes from an internal chord of B. The midpoint cosine polynomial, telescoping ranks of translated pair sequences, and the four sign classes give the cubic intersection estimate. The preceding mathematical proof and its prior sources are documented at c35dadb1ac50bb292c84b14929db8a65f9729418:circle-seventh-power/README.md.

The final module selects one site per outsider radius and uses the biggest of the actual two-observer intersections. Its Bonferroni sum holds on every selected subset. Testing t=floor(4D/m)+1 gives the power alternative. Applying the canonical theorem about the total number of distances in terms of unordered pair multiplicity, put K₀=|rareDistances A|+floor(|A|/2). The source concludes both

    s m ≤ 4K₀   or   m⁸ ≤ 5390³ K₀³ d⁴,
    s m ≤ 4K₀   or   m⁸ ≤ (40 K₀)⁷.

The exact terminal names are Erdos132.CircleSignedGrid.planar_spoke_overlap, distance_growth, rare_growth and uniform_rare_growth. The full checker verifies all 29 named source modules, exact blobs, the canonical statement, the pinned native Lean release, and the approved axioms. Await the stock verdict for this implementation.

## Exact physical regressions

The irregular integer-circle replay covers 2,187 planar configurations, 701,883 observer pairs of unequal positive radii, and 38,806 prefixes of chosen spoke palettes. It counts all unordered distances on sets of up to 371 sites. The largest measured intersection had 11 different squared distances. These tested configurations satisfy the small-radial-count branch.

The square-lattice replay counts every displacement with its exact multiplicity on fourteen full grids of 121 through 641,601 sites. Thirteen grids require the mixed-power branch, and ten require the canonical rare-distance power branch. The largest grid has m=96, s=51,609, d=270, D=195,113, and R=97,896. Positive squared distances determine exactly the same classes as Euclidean distances. No stochastic approximation or floating-point comparison of lengths enters these counts; all squared distances and multiplicities are integers within the exact machine range.

The earlier unconditional n/2 and 3n/4 fixed-density conclusions and their stronger additive-constant versions are properly attributed in the companion arithmetic note. These examples supply finite regression evidence, independent of stock formal verification.

## Sharpness of the consecutive-gap multiplicity

Two occurrences of the same gap genuinely occur with different physical radial pairs. Take α₀=0, α₁=π/2, α₂=π and β₀=π/3, β₁=π/2, β₂=2π/3. They obey cos β=(1/2)cos α. Both consecutive gap vectors equal (π/2,π/6). For a physical realization, the first ordered pin/core radii are (√3+1)/2 and (√3−1)/2 and the second radii are (1,1). Both sums of squared radii equal 2, while their cosine amplitudes are 1 and 2 respectively. Both spectra therefore realize the squared distances 1, 2 and 3 at the listed angles. The equal-sum case actually requires the quadratic-coefficient branch of the general gap lemma. This shows the repeated-gap multiplicity two is attained for unequal unordered radius pairs. It does not establish optimality of any final distance-growth exponent or coefficient.

The independent integer-grid replay also realizes fibres of size two. Its 1,000 grids consist of 85,001 translated monotone chains and 1,302,003 directed edges. Exactly 9,153 additions supply a second preimage of a grid edge, and none supplies a third.

Exact source and pinned 29-module checker: 77891bc29dc9acb875314303105240b12af29891.
