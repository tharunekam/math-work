# Heavy-owner bounds on five- and six-vertex supports

HEAVY_ATOM_CODES.md already establishes that at most one arbitrary vertex per side exceeds 3/4 and that at most one unmarked vertex exceeds 1/2. UNMARKED_HEAVY_CONCENTRATION.md gives the owner-pair inequality below with the additional residuals retained. HEAVY_PAIRS_AND_DIRECTIONS.md gives the stronger unrestricted cross-side result that at least one entire side has at most one vertex above 1/2. The following self-contained derivations apply these constraints to the five-by-six frontier, include the sum of charged owner endpoint marginals and record the general two-threshold count.

Take the coefficient-eight generic stationary reduction at threshold one, with fixed positive limiting support. Let i,j lie in part A, of weights p_i,p_j>1/2. Their nonempty marked predecessor sets are disjoint, since any common marked predecessor would have outgoing mass at least p_i+p_j>1. Choose one distinct opposite marked owner s→i, t→j; then i→t and j→s. In this square any face using both i and j costs p_i p_j>1/4 in its middle marginal, contradicting M_b≤3Z_A/4<1/4. Hence the pair s,t has a selected middle i or j, so M_st≥min(p_i,p_j). By the same-side difference test,

    8 min(p_i,p_j) ≤ 3 E_st ≤ 3(2−p_i 1_{i unmarked}−p_j 1_{j unmarked}).

Indeed E_st is the mass of marked distinguishing A vertices, each contributing to the outgoing budget of exactly one of s,t. Unmarked i or j consumes its corresponding outgoing budget but contributes no marked distinction. The budgets of the two marked owners sum to at most two. Multiple marked predecessors and nonsingleton signatures are allowed throughout.

Consequently at most one A vertex exceeds 3/4. At most one unmarked A vertex exceeds 1/2. If an unmarked vertex exceeds 6/11, no other A vertex exceeds 6/11. An unmarked vertex above 2/3 excludes all other A vertices above 1/2. Each claim follows by substituting the indicated strict thresholds into the displayed inequality.

A side of at most n positive vertices has mass at most 1+3(n−1)/4 by clipping individual weights to one. In particular a side of at most five vertices has mass at most four regardless of the opposite support size or mark count. ONE_SIDE_EXCESS_FOUR.md therefore rules out excess confined to its opposite part. Combining this with the minimum four-mark result of SIX_MARKS_CLOSED.md shows that, on five-by-six support, excess must occur on both sides. On the five-vertex side there are four marks and one excessive vertex. On the six-vertex side there are four or five marks, with at least one strictly excessive vertex. These statements about concentration and one-sided excess do not require a five-by-five numerical certificate.

More generally let H be any h≥2 vertices of weights greater than 1/2 in A and choose a marked opposite owner b_i for each. The owners are distinct. Write q_i for the weight of b_i, r_v=(1−U_v)_+. Adding the necessary pair charges in their marginal equations gives

    8 Σ_{i<j in H} (q_i+q_j) min(p_i,p_j)
      ≤ 6[h Z_A−Σ_{i in H}p_i r_i]−3Σ_{i in H}r_{b_i}².

A chosen face on each owner pair is distinct across pairs; summing the two endpoint marginals gives the left side as a lower bound after multiplying by eight. Each H-vertex points to at most h−1 selected owners since its own owner points to it, and all other A vertices point to at most h. This proves the upper bound from stationarity. In particular with p_i≥u>1/2 one obtains Σ q_i≤3h Z_A/[4(h−1)u]. Earlier singleton-owner estimates are special cases.

Run `node verify_heavy_owner_pairs.mjs` for the integer threshold consequences and the weighted sum identity checked on small sampled orientation/owner patterns.
## Heavy counts in both parts

If a and b are the numbers of marked vertices above 1/2 on the two sides, each sends at most one arc to an opposite heavy vertex. The complete a-by-b orientation therefore obeys ab≤a+b. If a≥3 then b≤1, and the only case with a,b≥2 is a=b=2. Adding the possible single unmarked heavy vertex per side, four heavy vertices in one part imply at most two heavy vertices in the opposite part. For thresholds strictly above 1/(u+1) and 1/(v+1), the analogous marked counts satisfy ab≤av+bu by the same directed edge count.
