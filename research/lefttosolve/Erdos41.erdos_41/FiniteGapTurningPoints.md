# Many reversals of monotonicity are necessary at a critical cubic deadline

For a finite centered integer B₃ row 0=a₁<⋯<a_k let g_i=a_(i+1)−a_i and D=max_i a_i/i³. Suppose the indices of its gaps can be partitioned into M consecutive intervals on each of which the gaps are monotone, with either direction allowed on each interval. There is an absolute constant C such that

    log k ≤ C(1+D+M log(2+D)).

Consequently every family with uniformly bounded cubic deadline needs Ω(log k) distinct monotonicity runs. If M=o(log k / log log k), then D≥c log k for all sufficiently large k. These hold for independent finite rows; a common infinite extension is unnecessary.

Unlike the count of strict decreases in FiniteLocalGapDrops.md, this estimate prevents a single sustained decreasing run, or any small group of such runs, from accounting for all the required decreases.

## Capacity across the monotonicity runs

Any consecutive block of n≥2 values has diameter at least n³/18. Its n(n+1)(n+2)/6 different unordered triple sums lie in an interval of at most three times that diameter plus one integers. Apply this also to the entire prefix.

Put H=k. Take all dyadic m in the finite band

    8k^(1/3) ≤ m ≤ k^(5/12)/4.

The band has at least (log₂ k)/12−6 scales, and a_(m/2)>H. At most four dyadic m per run boundary have [m/2,4m−1] meeting both sides of that boundary. Consider each of the remaining m inside its unique run [r,s]; necessarily m≥2r.

If the run is nonincreasing, all gaps from 2r to its end are at most (a_(2r)−a_r)/r≤8Dr². The m gaps in [m,2m−1] span an interval of diameter at least m³/18. Thus m²≤144Dr². All scales of this kind, combined across descending runs, number O(M log(2+D)).

In a nondecreasing run discard those m<(144D)^(1/3)r, again losing O(M log(2+D)) scales. The block from r to m then gives

    a_m−a_r ≥ (m−r+1)³/18 ≥ m³/144 ≥ Dr³ ≥ a_r.

Monotonicity of the gaps implies that each of the next 2m gaps, from index m to 3m−1, is at least the mean of the previous m−r gaps. Hence a_(3m)−a_m≥2(a_m−a_r)≥a_m. All gaps on [m/2,3m−1] are at most the mean of the following m gaps and therefore at most a_(4m)/m≤64Dm².

For each unordered pair of positive indices m/2<i≤j≤m put y=a_i+a_j. The interval (y−H,y] lies above a_j and ends at or before a_(3m). Its gap segments all have length at most 64Dm². It therefore contains at least max(0,H/(64Dm²)−1) row entries. For each entry a_l in that interval use the signed integer y−a_l in [0,H). It determines its ordered triple of indices uniquely. Indeed if two such signed values agree, move both negative summands across to obtain equal three-sums. The largest summand among the two negative entries must be the same on both sides, since each negative entry is strictly larger than both positive summands on its own side of the original signed expression. B₃ and the sorted order of each pair then identify all three indices.

There are at least m²/8 positive pairs. Different dyadic scales use disjoint positive index bands. Thus every retained scale contributes at least H/(512D)−m²/8 distinct integers to the same interval of H integers. The sum of m² over the whole band is at most H for large k, by the geometric sum and m≤k^(5/12)/4. The number of retained increasing scales is O(D). Adding the scales lost to boundaries, descending runs and the early part of ascending runs proves the estimate. For M=o(log k/log log k), either D>log k already, or M log(2+D)=o(log k) and the bound forces D≥c log k.

## Quantitative peak or valley on disjoint rank windows

For fixed D≤D₀ the earlier harmonic drop estimate in FiniteLocalGapDrops.md gives at least c(D₀)log k dyadic m with a gap g_i≥Tg_j for some m/2≤i≤j<4m, where T≥c(D₀)log k. On *both* exterior blocks [m/4,m/2−1] and [4m,8m−1], the minimum gap is at most C D₀m² by the global upper bound, and the maximum gap is at least c m² by the local diameter lower bound. (For large k these integral blocks lie within the row.)

If g_i≥m²√T, choose a small gap in each exterior block. The central g_i is larger than each exterior comparison by a factor at least c(D₀)√T. Otherwise g_j<m²/√T, and a large gap from each exterior block exceeds g_j by at least c√T. In either case the window contains a two-sided peak or a two-sided valley of factor at least c(D₀)√(log k). A dyadic residue class modulo six selects at least one sixth of these windows with no overlap. Thus not only reversal counts but also the amplitude of the reversals must grow in a positive fraction of disjoint multiplicative rank windows.
