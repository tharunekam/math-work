# Terminal nonrise through 42 signed elements at every level

For every n≥4, the last two original signed sphere counts satisfy g_{D−1}≥g_D whenever **g_D≤42**, for every possible signed multiplicity pattern. At n=3 the actual counterexample is the last step 9→10. This extends the all-level 32-point theorem without presuming a prime factorization, a zero-entry proportion, uniform mixing of the terminal sphere, or a terminal location in the integral chart.

## Half-word bottom rows rule out every short unintended translation

For n≥1025 an integral projective word of length at most **42** whose modular reduction is a translation is already an integral translation. Split a shortest spelling into two factors U,V, each of length ≤21. The bottom row of U is congruent up to sign to the bottom row of V⁻¹ since UV≡±Tᵏ. All entries of either bottom row have absolute value at most 469. Enumerate primitive rows starting at (0,1) under the three exact moves (c,d)↦(d,−c),(c,d+c),(c,d−c), identifying opposite rows. Through radius 21 the search has exactly 35,422 distinct rows and largest entry 469. As 2·469<1025, the congruence is an actual equality up to sign. Consequently the bottom row of UV is ±(0,1) and the integral translation exponent has magnitude at most 42 by the free-product syllable lower bound. The test needs no enumeration of full matrices or of moduli.

For n≥1025 the group Qₙ has at least n³/4 elements. Its cubic marked ball through 26 has at most 1+3(2²⁶−1)<1025³/4. Thus the signed diameter D≥27. All positive unpaired pure indices and the absolute values of all negative ones belong to {D−2,D−1}. As in the 24-point proof each is at most 0.465n. Their sums are therefore >42 away from zero modulo n. Any right-distance-two chain connecting the positive and negative sets would give an unintended translation with marked cost ≤2(p+1)≤42 for m=2p+s≤42 and s≥2. Hence the mixed components split into two reflected copies at all these sizes. The systole bound at n≥1025 exceeds 42, enough to lift each occupied component and its closed right neighborhood at these sizes (in the mixed case each component is either one of the two reflected ones, or has at most p paired sites).

## An extra pair of left predecessors exactly where the height bound needs it

Use the integer table M(p,s) of exposed-terminal-profile.cjs. Write j for the number of paired sites in each of the two reflected components containing s/2 unpaired sites. The earlier signed right-neighborhood lower bound is

    B=2M(j,s/2)+M(p−2j,0).

For m≤42 the only cases with B<2m are the following. All have p=2j, so there are **no remaining purely paired components**.

| Signed terminal m | Singles s | Pairs in each reflected component j | Deficit 2m−B |
|---:|---:|---:|---:|
| 34 | 2 | 8 | 2 |
| 36 | 4 | 8 | 4 |
| 38 | 2 | 9 | 2 |
| 40 | 4 | 9 | 4 |
| 42 | 2 | 10 | 2 |

For each unpaired −Tᵏ take the two physical left rotations ±S Tᵏ. These 2s points are mutually distinct. None projects into the right closed neighborhood used by B. Indeed any point of such a neighborhood can be reached from one of its own component's pure sites Tˡ by a right word of length at most 2j+1≤21. To see the bound, take a shortest distance-two chain from the set of its pure sites; the chain's internal nonpure locations come from at most j paired points in the entire component, and the final closed neighbor costs at most one additional step. If S Tᵏ were such a point, a word W of length ≤21 would reduce projectively to

    T⁻ˡ S Tᵏ = (−l, −1−lk; 1,k).

The integral bottom-left entry of W has absolute value ≤469, hence it equals ±1. Choose the sign making it 1. An integral determinant-one matrix with this bottom-left entry is exactly Tᵃ S Tᵈ, with a≡−l,d≡k mod n. Both |a| and |d| are at least D−2. In the reduced C₂*C₃ normal form the word Tᵃ S Tᵈ has at least 2(|a|+|d|)−2 syllables for a,d nonzero, by expanding T=sr and cancelling at the single interface (the four sign choices give this same lower bound). One marked step contributes at most two syllables. Its marked length is therefore ≥2(D−2)−1>21, a contradiction. These previously uncounted 2s points pay every deficiency in the table, establishing the mixed assertion. For 4≤n≤1024 all necessary original full signed rank comparisons follow directly from the earlier archived census.

## Three more purely paired sizes

For a purely paired terminal write q=m/2. In the disconnected case the exposed right-neighborhood lower bound summed over **every nontrivial partition of q** gives at least 2q for q=17,18,19 except for the partition 13+6 at q=19, where the sum can be 37. The paragraph below closes that case. In the connected case use the complete outer-edge shape enumeration from the 32-point theorem. To rule out spurious modular equalities among larger left images we check coordinate gcds. For every processed left image a and each point b in the right neighborhood, if the simple norm bound no longer suffices, compare a±b. A modular coincidence not already present integrally would require all four entries of a±b divisible by n. Computing their gcd, or stopping as soon as the running nonzero gcd is below 1025, excludes every such additional equality for all n≥1025. The integral trace tests remain valid with room to spare.

| Projective sites q | Rooted shapes below 2q | Classes | Classes with a three-step escape from every point | Largest tested trace magnitude | Extra sign/point comparisons | Classes admitting both left marks |
|---:|---:|---:|---:|---:|---:|---:|
| 17 | 61,012 | 4,983 | 1,271 | 39 | 1,848 | 0 |
| 18 | 275,182 | 21,685 | 4,781 | 56 | 84,630 | 0 |
| 19 | 1,299,630 | 98,323 | 19,374 | 75 | 1,137,388 | 0 |

Large branches are streamed. To reduce a shape up to left translation and reflection, choose the selected anchors minimizing the sum of squared Frobenius norms of the relative matrices, then take the smallest normalized code over tied anchors and both orientations. This is exact: for a left translation all relative matrices are identical, and conjugation by diag(1,−1) preserves their norms. Relative matrices receive distinct interned codes, so canonical comparison does not depend on probabilistic hashing. The computation checks safe integer ranges for the anchor score. Thus every remaining candidate is accounted for and at least one of the original left marks supplies enough additional neighbors. This settles all three purely paired sizes.

Run `node verify-mixed-and-paired-terminals.cjs` for the integer and finite geometry replays. The earlier all-level result through 32 and its independent long-cusp finite matrix test remain available. The middle and larger ranks of the original unrestricted problem remain open.

## The disconnected 13+6 case at 38 signed terminal points

Failure requires the two closed right neighborhoods to have their minimum sizes 25 and 12. Their union has 37 points and every left-marked point must stay in that union. Each left move is an isometry of the right graph, so the image of the 13-point component is still connected at distance two. If the two selected components have distance at least five, their closed neighborhoods have mutual distance at least three. A connected image then lies wholly in one neighborhood. Since 13>12 it must lie in its own 25-point neighborhood for each left mark. This contradicts the already-verified single-component classification at size 13.

The remaining components have mutual distance three or four. Up to left translation and the mark-reflecting involution, there are four exposed 13-point shapes of right neighborhood 25 and a single exposed six-point shape of right neighborhood 12. For each pair A,B, allow either reflected orientation of B and every marked word w of length 3 or 4. The second anchor has the form g=xwy⁻¹ with x∈A,y∈B. The 1,932 relative placement/orientation cases include 1,236 with disjoint right neighborhoods. For each such case let X=A∪gB and N its 37-point right neighborhood. Since every left rotation and translation must preserve inclusion of the entire image in N, fix one x₀∈A and consider just the 37 relative left maps zx₀⁻¹, z∈N. A rotation needs trace zero, a forward translation needs trace ±2 and cannot be the projective identity. The largest candidate trace magnitude is 68. When an image point is not integrally in N, test the four coordinate differences to each possible target with both signs. If every nonzero gcd is <1025, that image cannot be in N at any modulus under consideration. No placement admits both required left maps, even under this relaxed individual-point congruence test. This accounts for the only deficient disconnected partition. The exact replay is near-component-pairs.cjs and is included in the combined check.

## The 40-element terminal

At 20 paired projective locations the sole disconnected partition whose one-sided bound can miss 40 is 14+6, with respective right closed neighborhoods of sizes 27 and 12. The far-component argument applies because 14>12. At distance three or four the 14 exposed possible first shapes and the unique six-point second shape give 7,272 relative placement/orientation cases, 4,656 disjoint right neighborhoods, maximum candidate trace magnitude 99, and no pair of admissible left marks. For a connected component the exact enumeration gives 5,872,390 rooted inputs, 428,740 translation/reflection classes and 74,219 exposed classes. No class retains both a left rotation and a forward translation below the required threshold. The largest tested absolute trace is 100, largest processed left-image entry 7,442, and 9,083,104 extra signed target comparisons exclude modular coincidences. The mixed 40-element case was already covered by the half-word and predecessor argument. This proves the stated 40-point theorem at every n≥4.

## The 42-element terminal

The paired 21-site case has 26,839,842 rooted candidates in total, 1,890,998 classes under left translation and reflection, and 292,225 classes meeting the three-step exposure condition. No exposed class admits both a surviving left rotation and a forward translation. The greatest examined absolute candidate trace is 130, the largest processed image entry is 14,170 and 65,241,994 extra signed comparisons exclude spurious modular coincidences at n≥1025. To limit memory, the replay divides the enumeration into five parts according to det(Σ yyᵀ) modulo 1009, reduced modulo five. This is integral, invariant under both allowed equivalences and partitions all rooted cases exactly. The five numbers of rooted cases are 5,452,238; 5,357,426; 5,272,224; 5,358,330; and 5,399,624.

Among disconnected partitions only 13+8, 15+6 and 16+5 can have a deficit, one point in each case. The far-component reasoning uses the large component's inability to fit into the smaller component's right neighborhood. For the latter two partitions this already follows by cardinality. For 13+8 the two small extremal shapes have right neighborhoods of size 16. For each of four large extremal shapes, two small shapes, and both orientations of the small one, an embedding would have to send a fixed large point to one of those 16 locations. Exact sign/gcd membership checks exclude all sixteen shape/orientation combinations at every n≥1025. Thus if the components have right distance at least five both actual left images of the large component must stay in its own neighborhood, contradicting the connected enumeration.

At distance three or four, the relative placement searches for 13+8, 15+6 and 16+5 examine respectively 4,688, 42,792 and 157,014 placement/orientation cases. Respectively 2,968, 27,324 and 1,008 have disjoint right neighborhoods of total size 41, and none admits both required left moves. The greatest examined trace magnitudes are 110,142,110. Together with the complete mixed-case proof this establishes the all-level 42-point conclusion. The exact finite archive supplies all 4≤n≤1024 as before.
