# Fresh lengths after adding a point to a regular polygon

Let V be the vertices of a regular m-gon in the Euclidean plane, m≥3, and t=⌊m/2⌋. A length is called fresh here if it does not occur between vertices of V. For any point P outside V other than its center, the distances from P to V include at least

    ceil((t−2)/3) fresh lengths, or ceil((t−1)/3) when m is odd.

The first bound may be trivial at small m. It is linear in m as m grows. The proof is a direct comparison of the ordered chord lengths. It makes no first-discovery or prize claim.

## Distances from one point

Normalize the polygon to the unit circle, set θ=2π/m, and rotate coordinates so that P=(r,0) with r>0. A reflection in the horizontal axis, if necessary, puts a nearest-in-angle vertex at angle δθ for δ in [0,1/2]. Continue counterclockwise along the polygon to use the vertices with angles α_j=(j+δ)θ, 0≤j≤⌊m/2−δ⌋. All these angles lie in [0,π]. Write h=1+⌊m/2−δ⌋ for the number selected. Thus h≥t, and h=t+1 when m is odd.

The squared distances Q_j=1+r²−2r cos(α_j) form a strictly increasing sequence. The old squared chords are D_i=2−2cos(iθ), 1≤i≤t, also strictly increasing. Let b count selected Q_j missing from the old list. Exactly h−b pairs of entries match in increasing order.

For each match Q_j=D_i, put L=i−j. For a fixed integer L, β=(L−δ)θ gives iθ=α_j+β. The matching equation becomes

    2(r−cos β) cos α_j + 2 sin β sin α_j = r²−1.

If both coefficients on the left vanish, sin β=0 and r=cos β>0 imply r=1 and β is a multiple of 2π. Since L is integral and 0≤δ≤1/2, this forces δ=0. But then (r,0) is the selected angle-zero vertex, contrary to P outside V. Therefore the equation is a genuine line. An affine line meets the unit circle in at most two points. Distinct selected angles give distinct points on the circle. Hence each integer offset L accounts for at most two matches across the entire list.

Consider two matches (j,i),(j',i') with j<j'. The number of intervening matched entries is the same in the two lists. Therefore the increase in i−j equals the number of intervening unmatched old entries minus the number of intervening unmatched selected entries. The entire old list has t−h+b≤b unmatched entries; the entire selected list has b. The absolute change in offset is at most b. If there is at least one match, the range of offsets consequently contains at most b+1 integers. Hence h−b≤2(b+1). This inequality is immediate as well if there are no matches. It gives b≥ceil((h−2)/3), as required.

## Regular polygons with arbitrary additional points

Suppose A contains V together with k other points and n=m+k, with 1≤k<m. If at least one added point is not the center, let B equal the bound just proved for that m. Select its B fresh lengths. Discard radius one if it occurs among them. At every other fresh length, there are zero vertex-to-vertex pairs and at most 2k polygon-to-added pairs: for a fixed added point not the center, its circle of that radius meets the circumcircle in at most two points. If the added point is the center, that circle is disjoint from the circumcircle because radius one was discarded. These estimates use unordered pairs.

For any selected length to occur more than n=m+k times, there must therefore be at least m−k+1 pairs of added points at that length. Across all lengths there are just k(k−1)/2 such pairs. Thus the number R(A) of positive lengths of multiplicity at most n satisfies

    R(A) ≥ B − 1 − floor(k(k−1)/(2(m−k+1))).

The subtraction of one may be omitted when the center is absent. If k=0, or if the center is the sole added point, every old chord class has multiplicity at most m except possibly the radius class after adding the center. There are at least t−1 rare lengths in either case.

Consequently, for any sequence with m→∞ and k=o(m), one has liminf R(A)/m ≥ 1/6. For k/m→c<1 the same proof gives liminf R(A)/m ≥ 1/6−c²/(2(1−c)), which is positive for 0≤c<(√13−1)/6. This establishes a growth restriction for a class of sets with arbitrary interior or exterior additions. It does not prove the unrestricted minimum tends to infinity.

## The first remaining odd case

For n=15 a counterexample to the first question must have exactly seven distances by pair counting and the published maximum of thirteen points with six distances. Its diameter class is rare by Hopf–Pannwitz. If the diameter occurs e times, then 1≤e≤9 because each other length occurs at least 16 times. In fact e≥2: removing an endpoint of a singleton diameter would leave fourteen points with at most six distances. For e≥2 each of the other six length multiplicities is at most 105−2−5·16=23.

The graph of diameter pairs cannot have a vertex cover of size at most two. Otherwise delete two points covering all diameter pairs. The remaining thirteen points have at most six lengths and must have exactly six. They cannot form either nonregular model in Szöllősi–Östergård's Theorem 16 because each of these already has 24 equal pairs. Thus they form a regular 13-gon. At most one of the two other points is its center. By the one-point result with t=6 and h=7, the other introduces at least two fresh lengths, yielding at least eight distances in A, a contradiction. The six-distance classification, counts and references are in FINITE-CASES.md.

No unrestricted n=15 proof or counterexample follows from this vertex-cover restriction.
