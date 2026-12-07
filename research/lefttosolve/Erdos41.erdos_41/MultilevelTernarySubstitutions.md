# Exact ternary substitutions across arbitrarily many rich blocks

Let A be an ordinary integer B₃ set. A disjoint family of complete ternary trees can be built inside A from any prescribed, possibly adversarially selected, terminal roots, provided the earlier vertex blocks have sufficient capacity. Each node and its three children sum to an integer from a small common list at that level. The leaves from all trees are distinct. The statement holds on finite rows and gives a restriction on any candidate with positive lower cubic counting density.

## The exact finite theorem

Let F₀,…,F_h be disjoint nonempty finite subsets of A, h≥1. Write m_i=|F_i|. Let B_i bound the number of candidate integers in F_i+3F_{i−1}, for i≥1. For example use one plus the diameter of this sumset. Suppose m_{i−1}≥12. Choose ANY k≥1 distinct roots C⊂F_h satisfying

    3^(h−i) k ≤ m_{i−1}/12          for 1≤i≤h.

At each site c∈F_i one may additionally forbid up to m_{i−1}³/96 unordered triples of distinct sites from F_{i−1}. Put

    ρ = min_{1≤i≤h} m_{i−1}³ / (96 B_i).

Here 0<ρ≤1, since translating all distinct old triple sums by a fixed high vertex already gives binom(m_{i−1},3) candidate outputs. For any integer s≥1, one can choose at most s integers in a palette P_i at each level and a forest on at least

    k [1 − exp(−ρ s) (3^h−1)/2]

of the prescribed roots. Each root has a complete tree of height h, with nodes at level i in F_i. Each internal vertex c has three distinct permitted children a,b,d satisfying c+a+b+d∈P_i. All vertices of *all* trees at each level are distinct. Since the F_i are disjoint, this gives global vertex-disjointness both inside each tree and between trees.

Thus s=ceil((h log 3+log(1/ε))/ρ) suffices to retain ≥(1−ε)k arbitrary roots. Taking s=ceil(log(3^(h−1)k+1)/ρ) completes all k roots: at each level the number of unfinished nodes after these rounds is less than one. The latter conclusion uses the per-level count below, rather than rounding the sum of upper bounds.

Fix a level i and process the nodes of the currently surviving roots from top to bottom. At that level there are at most 3^(h−i)k≤m/12 targets, where m=m_{i−1}. Within this stage reserve every old site already used by any target. At most 3m/12 old sites can ever be reserved, so at least 3m/4 are still free in every round. There are ≥m³/48 unordered triples of distinct free sites: when m≥12 the three factors before division by six are each ≥m/2. Even after applying each target's own forbidden list at least m³/96 options remain. For a fixed target c all these options give distinct sums, by B₃. Across u unfinished targets there are at least u m³/96 incidences. Therefore some integer t hits at least ρu targets.

At that t the selected old triples are automatically pairwise disjoint. If representations for c≠c' shared an old site, cancelling it would give an old-pair-plus-c triple equal to an old-pair-plus-c' triple. B₃ and the disjointness of F_i and F_{i−1} force c=c'. Thus we can commit all these choices together without a further loss. The reserved set enforces disjointness between successive values of t. After s rounds at most exp(−ρs)3^(h−i)k targets remain. Discard their roots, at most one root lost per failing target, and continue to the next old block. Summation proves the theorem. The proof even allows changing the forbidden lists for each unfinished target between rounds while respecting the size bound.

## Common translations and the size of the offset set

Eliminate the internal levels of a tree rooted at c. Let L_c be its set of exactly 3^h oldest leaves. For its internal nodes at depth j below the root let n_{j,t}(c) count those which use t∈P_{h−j}. These are nonnegative integers summing to 3^j. Direct expansion gives

    c = (−1)^h Σ_{a∈L_c} a
      + Σ_{0≤j<h} (−1)^j Σ_{t∈P_{h−j}} n_{j,t}(c) t.

Consequently the total offset is in a common finite generalized arithmetic progression of rank at most hs. Its cardinality is at most

    ∏_{j=0}^{h−1} binom(3^j+s−1,s−1) ≤ ∏_{j=0}^{h−1} (3^j+1)^s.

No offsets at individual tree addresses are recorded in this count. At least (1−ε)k divided by this product of the prescribed roots therefore share ONE exact translate of the signed oldest-leaf sum. Their 3^h-element supports are completely disjoint. For fixed ρ>0 and ε=1/2, the cardinality upper bound is exp(O_ρ(h³)), even as h grows. Arbitrarily overlapping forbidden lists at every vertex were already allowed.

## Uniform applications to a cubic-density candidate

For an infinite positive-cubic-density row choose 0<δ≤1 so that A([0,T])≥δ T^(1/3) for all sufficiently large T. The unconditional interval packing upper is 4T^(1/3) for T≥1 by B₃. Choose a fixed R≥(8/δ)^3, put T_i=R^i T₀, take F₀=A∩[0,T₀] and F_i=A∩(T_{i−1},T_i] for i≥1. For large T₀ each m_i≥β T_i^(1/3), β=δ/2, and B_i≤5T_i. Thus ρ≥β³/(480R), uniformly in depth, and one may take any k≤β T₀^(1/3)/(12·3^(h−1)) arbitrary terminal roots. The same implications hold under these finite block counts without an infinite-row assumption.

Writing n=T₀^(1/3), fixed h produces trees for essentially every one of any allowed k roots with palettes bounded independently of n. Even for h=o((log n)^(1/3)) and k of order n/3^h, the single-common-translation conclusion still retains n^(1−o(1)) roots, while each uses 3^h disjoint leaves. Taking a small constant times (log n)^(1/3) gives ≥n^(1−ε) roots with exp(c_{δ,ε}(log n)^(1/3)) leaves each, for suitable positive c_{δ,ε}. Without demanding a common final translate, the forest covers all selected roots with O_δ(log(k+1)+h) shifts per level, including h comparable to log n whenever the explicit leaf budget permits. The common small palettes and common translation are exact integer conclusions.

## One shared integer per entire level

There is a complementary variant with precisely ONE t_i shared by every node of level i. Start at the oldest block with V₀=F₀ and work forwards. Given m=|V_{i−1}|≥3, each c∈F_i yields exactly binom(m,3) distinct shifts c+x+y+z. The average output fiber has size at least α=|F_i|binom(m,3)/B_i. At least binom(m,3)/2 shifts support size ≥α/2, since the other shifts account for at most half the total and every single fiber has size ≤|F_i|. Choose any of these shifts, and let V_i be its targets. Their triples of V_{i−1} sites are disjoint by cancellation, hence their entire previously constructed subtrees are disjoint. This guarantees disjointness at every stage, without requiring that independent choices of shifts in different branches be compatible.

In the above cubic windows let γ=β/(270R) and b=min(1/2,β√γ). Since binom(m,3)≥m³/27 for m≥3, the normalized size v_i=|V_i|/T_i^(1/3) obeys v_i≥γ v_{i−1}³. Therefore v_i≥b^(3^i), as long as n b^(3^h)≥3. In addition every preceding successful shift-vector has at least binom(|V_{i−1}|,3)/2 choices for the next whole-level shift. With h≤(1−ε)log₃log n one obtains n^(1−o(1)) terminal roots and 3^h oldest leaves for each, now with a single t_i per level. Elimination gives the same translation t_h−3t_{h−1}+⋯+(−3)^(h−1)t₁ for all these roots.

TwoShellPairPatternTransfer.md and ThreeRoleMixedPairPatterns.md give matched two-sum translations in two or three ranges. TwoOldRankFourSumExpansion.md bounds support size with two old and two new coordinates. The results above use the one-new/three-old fiber through a fixed total and repeat it from either end through an unbounded number of actual disjoint integer blocks. They give exact necessary structure. No incompatibility for every positive δ is proved here.