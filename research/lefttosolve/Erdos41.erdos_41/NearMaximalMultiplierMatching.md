# Where nonisolated edges of a near-maximal native multiple spectrum can occur

Let A be an arbitrary ordinary integer B₃ set, and let S={1≤j≤K:jd∈D⁺(A)} with arbitrary integer stride d≥1. Each native j has a unique pair of old endpoints. An edge is called nonisolated if it shares an old endpoint with the edge for a different member of S. Write L=floor(K/2), u=ceil(K/2)−|S|. The bounds below are uniform in A and d.

For all sufficiently large K with |S|≥23K/50 the following alternatives hold, using the exact stability theorem ExtremalNativeMultiplierSpectra.md.

* If S consists of odds, every nonisolated label lies in [K−4u−32,K].
* In the other alternative every nonisolated label lies in [L−4u−5,L+14u+32] or [K−10u−32,K].

The number of nonisolated edges is O(u+1), and is o(u) along any family with u→∞. In the latter conclusion the density condition |S|≥23K/50 is retained. For every large v there are integer examples with u comparable to v, growing K/v, and at least v exp(−C√log v) nonisolated labels for an absolute constant C. In particular the exponent one in the upper bound cannot be replaced by any smaller fixed exponent even when u=o(K).

## Odd case

There are u missing odds in [1,K]. Edges of two distinct odd lengths p,q from S cannot meet at their two lower or two upper endpoints: this would give a nonzero even native |p−q|≤K. If they concatenate, their sum g=p+q is an even native integer, necessarily K<g≤2K. Every decomposition of g into two odd members of S requires an interior old site on the unique g-edge. In each length-K grid interval, no old sites of the same parity of d-coordinate can both occur, so it contains at most two old sites in a fixed residue class modulo d. The g-edge of length at most 2Kd therefore contains at most six potential division points, even including endpoints. The unrestricted number of unordered decompositions of g by positive odds ≤K is at least (2K−g)/4−2, and removing u missing odds loses at most u such pairs, since each odd has a unique partner. Thus g≥2K−4u−32. Both p and q are at least K−4u−32.

## Upper-half case

The earlier stability theorem gives m=min S>K/3, m≥L−4u−5 and at most 5u+6 missing elements of U=[L+1,K]. Points of A in each residue class modulo d have spacings at least md. Two incident edges on the same side of a common endpoint must differ by at least m. The smaller label is between m and K−m≤L+4u+6, and the larger is at least 2m≥K−8u−11.

If the two edges concatenate, let g be the sum of their positive labels. There are at most six possible native unordered splits g=p+q with p,q∈S, since their midpoints must be on the single g-edge and are md-separated, with g≤2K. The number of ordered pairs p,q∈U summing to g is max(0,min(g−2L−1,2K−g+1)). Passing to unordered pairs costs a factor at most two. Each missing U-label rules out at most one unordered pair. Thus g≤K+10u+25 or g≥2K−10u−23. In the former case each label is ≤K+10u+25−m≤L+14u+31; in the latter both are ≥K−10u−23. This proves the localization.

To deduce o(u), form the symmetric palette consisting of both signs of the stride-d multiples of the indicated boundary intervals, restricting to positive multipliers in [1,K]. It has O(u+1) elements, and for u→∞ its cardinality is comparable to u. Its doubling constant is bounded uniformly: it is a union of at most four equal-stride arithmetic progressions of lengths O(u+1). A nonisolated S-edge has its incident partner in the same boundary palette. The bounded-doubling matching theorem in SmallDoublingGapMatchings.md consequently gives o(u) such edges. This uses the previous all-palettes o(length) theorem only on the localized boundary, rather than its length-K original domain.

## Nearly linear lower examples at arbitrarily sublinear deficits

Take K≥100v and L=floor(K/2). Let T⊂[1,floor(v/10)] contain no nonconstant three-term arithmetic progression. For each t∈T put

    r_t=K−3v+t,       s_t=K−v+t,       g_t=2K−4v+2t=r_t+s_t.

Use one independently marked three-site component {0,r_t,g_t} for each t. For every j∈J=[L+1,K−10v] also append one independently marked pair {0,j}. All markers are upper digits, chosen far apart and larger than the total low-coordinate span. The true labels up to K are exactly S=J∪{r_t,s_t:t∈T}, with 2|T| nonisolated labels and u=10v−2|T|. Growing K/v lets the relative deficit tend to zero.

To verify B₃, compare any two equal triple sums. Separate the counts at each marker. At one three-site component the only primitive affine relation has total positive degree (r_t+s_t)/gcd(r_t,s_t)>3, since gcd(r_t,s_t)≤2v and K≥100v. For three different markers a nontrivial equality would give a Schur relation among their positive gap labels. All small labels are in [L+1,K], and the only large labels are the g_t. Two small labels cannot sum to another small label. A small pair involving J sums below the smallest g_t. Two r-labels sum below every g_t while two s-labels sum above every g_t. The remaining possibility r_i+s_j=g_t is equivalent to i+j=2t and therefore forces i=j=t, all at one marker. A large plus any other exceeds every large. All labels at different markers are also distinct.

For the two-plus-one count split, positive two-term discrepancies at a three-site component are r_t,s_t,|r_t−s_t|,g_t,2r_t,2s_t,2g_t,2r_t+s_t,r_t+2s_t. The first, second and fourth are its own unique gaps. The absolute difference is 2v<L+1, the two single doubles fall strictly below or above every g_i while exceeding K, and the last three exceed the largest g_i. At a pair-component only j or 2j can occur; j is unique and 2j∈(K,2K−20v] is below all the large g_i. Thus no nonzero two-plus-one discrepancy bridges different markers.

Behrend's progression-free sets ([original paper](https://pmc.ncbi.nlm.nih.gov/articles/PMC1078964/)) give |T|≥v exp(−C√log v) for all sufficiently large v after altering the absolute constant. Absolute positions in this lower construction may have large diameter. It describes the power exponent of the uniform localization consequence; the separate all-exact-profile cubic-diameter construction is in CriticalMultiplierExtremizers.md.

The same exponent can be attained by *mandatory* disjoint Schur triangles inside the recorded spectrum. For even K=2L take r_t=L−3v+t, s_t=L−v+t and g_t=K−4v+2t, with central isolated labels J=[L+10v,K−10v]. Now every one of r_t,s_t,g_t is recorded. The only positive sums reaching an element of this set are r_t+s_t=g_t. A low label plus an element of J exceeds K, two low r-labels land below the g-range and above J, and two s-labels land above g and above J. The progression-free test handles the cross sums. Two differences within a marked triangle add only their own labels, small |r_t−s_t|, native-forbidden doubles outside the central and g ranges, or numbers exceeding K. The same independent-marker proof applies. The deficit is 20v−1−3|T| and the number of nonisolated labels is 3|T|. In particular the internal true Schur matching in DenseMultiplierMinimum.md can have u^(1−o(1)) mandatory triangles at sublinear deficits.
