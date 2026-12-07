# Finite observer-palette second moments

For a finite planar configuration A, let m≥3 of its sites lie on a positive-radius circle B. Let s count the occupied positive radii about its center other than that of B, d count B's distinct positive chord lengths, D count all distinct positive distances in A, and R count canonical rare lengths. We obtain two finite alternatives:

* sm ≤ 4D or m⁸ ≤ 1760³ D³ d⁴.
* sm ≤ 20D or m⁸ ≤ (20D)⁷.

In the mixed estimate, a core with d≤Km has D ≥ min(sm/4, m^(4/3)/(1760 K^(4/3))). This is stronger than the uniform seventh-power conclusion for a small internal chord palette.

Both alternatives hold with F = R + ⌊|A|/2⌋ substituted for D. In particular D ≥ (m/20)min(s,m^(1/7)). These refine the 5390 and 40 constants in the W50 seventh-power proof. The two-observer geometric estimate and attribution are recorded in the sibling circle-seventh-power and circle-physical-spokes directories.

Choose an observer for each of the s radii. Its palette S_i consists of distances to B and has at least m/2 members by circle intersections. These are all realized positive distances in A. The common two-observer bound I satisfies |S_i ∩ S_j| ≤ I for i≠j and I³m² ≤ 220³d⁴. Let c_v count palettes containing global label v, and put a = ∑c_v. Then

    sm ≤ 2a,
    ∑c_v² = a + ∑_{i≠j}|S_i∩S_j| ≤ a + s(s−1)I,
    a² ≤ D∑c_v².

In exact undivided form, s m² ≤ D(2m+4(s−1)I). This follows by monotonicity of a²/(a+s(s−1)I) for a≥sm/2 and is recorded in the scalar module as undiscretized.

The middle equality counts ordered pairs. The last inequality follows by summing 2xy≤x²+y² over all pairs of labels. For any nonnegative integer k, either sm≤2(k+1)D or a≥(k+1)D. In the latter case k a² ≤ (k+1)D s² I and k m² ≤ 4(k+1)D I. Cubing and multiplying by m² gives k³m⁸ ≤ (880(k+1))³D³d⁴. Set k=1 for the first alternative and k=9 for the second, using d≤D and 8800³≤9³20⁷. This count has no upper bound on the number or the proportion of outsiders.

The two generic modules have a focused stock checker. CirclePhysicalMoment.lean implements the actual Euclidean and canonical adapters, and physical-manifest.json records the 32 exact source inputs for a joint check. Acceptance requires a direct exit status and axiom report. The computational replay verifies 2,197,040 finite incidence matrices, including 249,111 beyond the four-threshold branch and 9,108 beyond the twenty-threshold branch.

The underlying two-observer argument uses the W50 concentric-circle repeated-gap bound and separate signed angular lifts for each observer. Earlier W50 signed-lift work also obtains polynomial bounds using Mehta's formally checked convex-incidence theorem. The new arithmetic here is the second moment of all observer palettes.

Original Euclidean theorem and canonical adapter: 77891bc29dc9acb875314303105240b12af29891. Independent exact physical data replays: 8575f0611a6cc7218ccc21c2d96eeb942fbc3766. The full two-observer angular proof credits the preceding W50 work in c35dadb1ac50bb292c84b14929db8a65f9729418.
