# Exact four-column isoperimetric comparison at every original signed radius

Fix n>2. Work with the original signed S,T generators and denote word distance by ℓ. Let U_r={ℓ≥r}, B_r={ℓ≤r}, and g_r=|{ℓ=r}|. For any X in the original group and every primitive first column v=(a,c), write h(v) for the number of matrices of X with first column v; 0≤h(v)≤n. Let J(a,c)=(−c,a), and set m_n(t)=0 for t=0, m_n(t)=min(n,t+2) otherwise. Define the computable quantity

    E_n(h) = Σ_v [max(m_n(h(v)), h(Jv), h(−Jv)) − h(v)].

Then for every radius r≥1, g_(r−1)≥E_n(h_(U_r)). For every r≥0, g_(r+1)≥E_n(h_(B_r)). Both bounds depend only on the first-column marginal. In particular an adjacent comparison is certified as soon as the applicable bound is at least g_r.

## The four-row cylinder and exact profile for fixed marginals

Let left S and right T act on a matrix. These actions commute and each changes original distance by at most one. Right T has order n and runs through all determinant-one matrices with the same primitive first column: for one completed matrix M, every other such matrix differs on the right by a unique T^k, since M⁻¹ times that matrix has first column (1,0). Left S has order four on primitive columns because J²v=−v; −v=v would imply n|2 by primitivity. Thus its column orbits partition the original marked graph into disjoint C₄□Cₙ subgraphs, every vertex present, with coordinates S^i M T^j.

In a row with q>0 sources the closed two-sided horizontal neighborhood has at least min(n,q+2) points: either a single complementary gap contributes its two ends, or at least two gaps each contribute one end. The adjoining rows send their full sources injectively as well. The union of these three sets has size at least their maximum, hence the formula. This is exact among arbitrary subsets with those four prescribed row populations. For each t take the first t cyclic labels in the order 0,1,−1,2,−2,… (duplicates omitted). They form nested intervals I_t satisfying N[I_t]=I_min(n,t+2) if t>0. With these intervals in the same horizontal coordinate system in all four rows the union has exactly the maximum size on every row. Subtract |X| to obtain the exterior count. All exterior targets are at r−1 for U_r and at r+1 for B_r.

## The sharp cylinder profile knowing only the total on a column orbit

For n≥7 and k selected vertices in a single C₄□Cₙ, the least possible exterior has size β_n(k) as follows.

| Position | Exact exterior size |
|---|---|
| k=0,1,2,3,4,5 | 0,4,6,7,7,7 in order |
| 6≤k≤4n−13 | 8 |
| 4n−k=0,1,…,12 | 0,1,2,3,4,4,5,6,6,7,7,7,7 in order of increasing complement |

For the proof, write q_i for the four row counts, reduce to the preceding maximum formula and minimize. If every nonempty row has at least two omissions, four occupied rows give at least eight exterior sites. With three rows occupied the empty row contributes at least two unless both adjoining rows have size one. In that latter case, when k≥6 the opposite row is at least four and sends at least one extra site beyond each of their usual three. With two adjacent occupied rows, the two empty rows acquire their respective neighbors in full, giving boundary at least k+4. Two opposite occupied rows give at least 4+2max(q_i)≥4+k. A single occupied row gives at least 2+2k. Hence the minimum is at least eight for k≥6 in this case. For 6≤k≤4(n−2), balanced four positive row counts, differing by at most one, attain eight.

If a row is full or one short, every count differs from the maximum by at most the total exterior (follow a path of neighboring rows). Thus if the exterior is at most seven, every row has at most eight omissions. At n≥10 all rows are then positive. In terms of their omissions y_i, each term is max(min(2,y_i),y_i−y_(i−1),y_i−y_(i+1)). Checking y_i∈{0,…,8} shows that boundary below eight is impossible with at least 13 omissions when min_i y_i≤1, and produces exactly the displayed last thirteen minima. The complete independent check over 9⁴ tuples is in the verifier; extremizing tuples also give all the upper bounds for the small complements. The small k≤5 minima are checked on the finitely many four-part compositions (they are unsaturated at n≥7). For n=7,8,9, direct four-row enumeration checks all k. Together these arguments prove the table for all n≥7.

Consequently at ANY radius and with arbitrary total population, an upper tail containing at most eight points per four-column orbit has g_(r−1)≥|U_r|, and a ball satisfying the same condition has g_(r+1)≥|B_r|. For arbitrary occupancies one can sum the exact β_n(k) across the orbits or use the stronger E_n(h) first-column bound. A torus filled deep in the tail contributes eight even if many more than eight points lie in it.

## A parity strengthening for even levels

For even n all steps change the parity of the registered word metric (use reduction to SL₂(F₂) and the sign of its permutation of the three nonzero vectors). In X=U_r or B_r take p=r modulo 2. Write h_p(v),h_(1−p)(v) for the two parity counts. On the n-cycle of a row the p-colored points occupy alternate sites. Their open horizontal neighborhood in the opposite sites has at least min(n/2,h_p+1) when h_p>0, and zero otherwise; in the coarse n/2-cycle it is the sum with two consecutive shifts. On row v the two vertical open neighborhoods have sizes h_p(Jv) and h_p(−Jv). Subtracting the entire opposite-color population of this row and truncating below at zero leaves genuine exterior points. Summing these maxima lower bounds the same next or preceding rank. This certified 671 of 835 increasing-side and 268 of 363 decreasing-side comparisons across the even levels 4…98 when combined with the first bound, versus 638 and 227 respectively from the unsigned row-count formula alone. All counts throughout refer to the original signed metric.

## Original full walks and terminal data

The verifier constructs the literal four-matrix Cayley graph independently at every level 3…99; all 97 walks agree at every rank with the archived original histograms. Using first-column counts alone, the first two-sided inequality certifies 1,305 of 1,714 comparisons before the first mode and 424 of 687 after the first mode. A comparison counted here is certified from neighbors and column counts alone, without using the observed adjacent total as the premise. Additional parity certificates are as above.

On the 285 levels n≥4 with complete original terminal coordinates, including **every odd n≤1024 whose terminal population exceeds 24**, the first-column formula gives a strict final drop in all 285. Across odd terminal samples the weakest certified ratio is 68/64=17/16 at n=967. The calculation includes no matching routine, no test of individual rotation or translation overlaps, and no exceptions for the marked normalizer. It is a sufficient certificate at every principal modulus; the data do not assert its sign at each unresolved infinite-level rank.

Reproduce all numerical claims via `node verify-column-cylinder.mjs`. The finite-census inputs and first-column source populations are bound to the original W248 walks and preserved in the adjacent JSON.
