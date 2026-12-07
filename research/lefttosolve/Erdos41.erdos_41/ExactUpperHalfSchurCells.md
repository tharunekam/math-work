# Exact upper-half Schur count and finite B₃ cell budget

For S⊂{1,…,2r} with |S|=r+e and 0≤e≤r, count ordered pairs (x,y)∈S² with x+y∈S and x+y>r. The minimum is (3e²−e)/2. Equality holds at S={1,…,r}∪{2r−e+1,…,2r}.

If the top s places are vacant, the lower bound increases by s e. For the maximum c, let F=S∖{c}. Both F and c−F lie in [1,c−1]; their intersection counts the ordered representations of c. Thus the maximum has at least 2e−1+s representations. When e>0 the maximum exceeds r. Erasing c and increasing s by one yields the formula by induction. In the attaining family the target 2r−j, 0≤j<e, has j+1 low+low representations and 2(e−1−j) mixed ones. Two high summands exceed 2r.

For a true B₃ set A⊂ℕ with n_i=|A∩[iT,(i+1)T)| and integer T≥1, the sum of n_i n_j n_(i+j) over any finite collection of distinct ordered positive index pairs is at most 2(3T−2). Each tuple gives 1≤x+y+T−z≤3T−2. As i,j>0, z differs from both x and y. Three-term uniqueness recovers z and the positive pair as a multiset; the comparison x≤y recovers the positive order. The sites recover all three cell labels, including across separated target ranges. The count includes i=j and x=y.

Let the upper halves (r,2r] of a family of cell-index intervals be disjoint. Suppose S_r⊂[1,2r] has at least r+e_r members, each corresponding to a cell containing at least w_r sites. All ordered Schur pairs counted at different scales have disjoint target ranges. Consequently

    Σ_r w_r³ (3e_r²−e_r) ≤ 4(3T−2).

The native checker exhausts the subsets for r≤9 and tests the exact maximizing-slack inequalities and achieving sets. It also checks 512 widths in three true B₃ parents. UpperHalfSchur and SchurCellPacking are the component Lean sources. OriginalSchurCellPacking uses the upstream NtupleCondition. Their pinned jobs must supply the formal receipts.

## All thresholds and all deficit terms

Let c_j, 0≤j<e, be the e largest points of S in decreasing order. Write H for the complement of S in [1,2r] and U for the remaining r points of S. The exact excess over (3e²−e)/2 is the sum of three nonnegative integers: the number of upper-half Schur triples on U, the sum of 2r−j−c_j over j, and the total number of ordered H-pairs whose sum is among the c_j. Indeed the sites below c_j and their reflection across c_j/2 have union in [1,c_j−1]. The missing part counts exactly the hole pairs with target c_j. This proves the full identity and classifies equality without assuming uniqueness of the displayed extremizer.

For observed occupancies n_i define E_r(k)=max(0,#{i∈[1,2r]:n_i≥k}−r). Summing the per-level bound with weights k³−(k−1)³ gives

    Σ_r Σ_{k≥1} (k³−(k−1)³)(3 E_r(k)²−E_r(k)) ≤ 4(3T−2).

A pair (i,j) can serve at most one shell since its target i+j is fixed. At successive k it contributes only while k≤min(n_i,n_j,n_(i+j)). The sum of its layer weights is therefore the cube of that minimum, at most the original occupancy product. Equivalently, in terms of decreasing cell counts n*_1,…,n*_(2r) in the first 2r cells,

    Σ_r Σ_{j=1}^r (3j−2) (n*_(r+j))³ ≤ 2(3T−2).

The square-excess differences are 6j−4. Consequently L_r=Σ_{j=1}^r n*_(r+j) obeys Σ_r L_r³/r≤(8/3)(3T−2). Hölder gives L_r³ ≤ Σ_j (3j−2)(n*_(r+j))³ times (Σ_j(3j−2)^(−1/2))². For j≥2 concavity of the square root gives (3j−2)^(−1/2) ≤ (2/3)(sqrt(3j−1/2)−sqrt(3j−7/2)); at j=1 use 1≤(2/3)sqrt(5/2). The square of the sum is at most (4/3)r.

The second checker verifies the sorted-layer identity, original product budget and Hölder consequence on all 65,536 arrays of eight cells with four possible values each, then checks five radii in every one of 1,536 genuine B₃ width scans. The first checker separately tests the exact hole and displacement identity for all 207,860 subsets of size at least half at r≤9.

## Using the full palette with a zeroth cell

There is an exact joint improvement for the true parent. Every integer z with −T+1≤z≤2T−2 has at most one proper signed representation with its positive pair unordered, including a repeated positive. Such a representation cannot be a site. Counting all nonnegative cell indices satisfying i+j=k, including the previously unused zero cell, yields

    n₀ choose(n₀,2) + n₀ Σ_{j>0} n_j(n_j−1)
       + Σ_{1≤i<j} n_i n_j n_(i+j)
       + Σ_{i≥1} choose(n_i+1,2) n_(2i)
       + |A∩[0,2T−2]| ≤ 3T−2.

For zero/zero records fix the subtracted site and choose the unordered positive pair with replacement from the remaining n₀−1 sites. For zero/positive records the high positive and subtracted sites must differ within C_j. Every record in different terms has a distinct signed label; every native site is excluded by the pair-sum uniqueness consequence of B₃. The same formula follows for infinite A by exhausting finite sets. Translating the parent by T−1 makes C₁,…,C_(2r) cover the genuine positive-site prefix [1,2rT] in the original coordinates. Thus the order-statistic bound above applies to the unmodified positive counting function without a zeroth-cell loss.
