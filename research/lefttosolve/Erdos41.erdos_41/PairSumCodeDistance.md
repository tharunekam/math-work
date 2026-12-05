# Exact large-cardinality minimum distance of the B₃ pair-sum encoding

For every n≥52 the minimum symmetric-difference distance between the unordered pair-sum sets A+A and B+B of two different n-element integer B₃ sets is **exactly 2(n−1)**. Pairs allow repetitions. Consequently, when n is known, the optimal guaranteed unique-decoding radius is n−2 arbitrary insertions or deletions of integer sites. There is a finite exhaustive decoder even if the original vertices can have either sign.

## A small pair-sum loss preserves most vertex differences

Let S=A+A, T=B+B, and k=|S∖T|=|T∖S|. Suppose k≤n−2. For every unordered vertex pair a>b of A, all n translated pairs of sites (a+x,b+x), x∈A, belong to S. These are n distinct pairs at the distinct positive displacement h=a−b. If h∉B−B, at most (2n+1)/3 survive in T by [PairSumShiftGap.lean](PairSumShiftGap.lean). Thus that displacement loses at least (n−1)/3 translated pairs.

A single missing site z=u+v destroys at most 2(n−1) such pairs counted over all positive original displacements. Its unique unordered A representation has at most two choices for the common summand x, and at each choice the other endpoint replaces the remaining summand by one of n−1 other original vertices. Let M be the number of unordered A pairs whose difference is absent from B−B. Summing gives M(n−1)/3≤2(n−1)k, hence M≤6k.

Let w be the largest overlap of A with any translate or reflected translate of B. The dense difference graph inequality 4e≤n(n+2w−4), where e=n(n−1)/2−M, now gives

    w≥n/2+1−2M/n≥n/2−11+24/n.

See [DenseDifferencePatterns.md](DenseDifferencePatterns.md) for the proof by common-neighbor counts.

## The large affine overlap has the correct position and orientation

For any nonzero translation its pair-sum overlap with T is at most n, since every nonzero shift of T has at most n records. For a reflection of B its pair-sum overlap is at most 3n/2. Indeed, reflect the pair-sum set about an arbitrary H/2. Two different four-term multisets of B with sum H have disjoint vertex supports, by cancelling a shared vertex and using B₃. One multiset with k=1,2,3,4 distinct vertices gives respectively at most 1,3,4,6 distinct two-sums in a splitting. Each is at most 3k/2, and summing disjoint supports gives the bound. These arguments apply to any ambient integer translation or reflection.

If B' is the copy realizing w, its w shared vertices with A supply w(w+1)/2 pair sites in S∩(B'+B'). At least w(w+1)/2−k of these are in T. This is strictly greater than 3n/2 for n≥52. For n=52,53 the displayed lower bound gives integer w≥16 and 136−(n−2)>3n/2. For n≥54 one may use w≥n/2−11, for which (n/2−11)(n/2−10)/2 exceeds 5n/2−2 already at 54 and increases faster thereafter. A nonidentity affine copy would violate the previous bound. Therefore m=|A∩B|≥w in the original coordinates.

## At most one vertex could have changed

Put C=A∩B and d=n−m. For each x∈A∖B, at most one c∈C can have x+c∈T. If two such equalities give x=b₁+b₂−c=b₃+b₄−c', neither positive summand in either expression equals its negative summand because x∉B. B₃ then forces c=c' by applying triple uniqueness to b₁+b₂+c'=b₃+b₄+c. This is the signed two-sum fiber identity in [FullPairWindows.lean](FullPairWindows.lean). The dm sites x+c are all distinct by B₂ within A. Hence

    k≥d(m−1)=d(n−d−1).

If d≥2 then 2≤d≤n/2+11, and the concave quadratic d(n−d−1) attains its minimum on this interval at an endpoint. Both 2(n−3) and (n/2+11)(n/2−12) exceed n−2 for n≥52. Thus d≤1.

Now let d=1 with A=C∪{x}, B=C∪{y}, and δ=x−y≠0. Outside C+C the two sets have n pair sites each. Their intersection can contain at most one site of each of the following three types:

1. x+c_i=y+c_j for c_i,c_j∈C, unique by the nonzero-difference property of C.
2. 2x=y+c, which requires c=x+δ∈C.
3. 2y=x+c, which requires c=x−2δ∈C.

At most one type can occur. Types 1 and 2 together give x+c_j=(x+δ)+c_i, impossible by B₂ in A since x∉C. Types 1 and 3 are excluded analogously in B. Types 2 and 3 together give 3x=(x−2δ)+2(x+δ), contradicting B₃ in A. Thus k≥n−1 if d=1. This contradicts k≤n−2, completing the lower bound.

For equality, take any (n−1)-element positive B₃ set C with distinct c,d, choose x so large that x and y=x−(d−c) both exceed 3 max C, and compare C∪{x} with C∪{y}. Each is B₃, since triple sums first determine their number of new summands. The site x+c=y+d is shared, and the one-vertex calculation excludes any further shared sites outside C+C. The distance is 2(n−1).

## Decoding on the full integer line

If an observed finite set U has |U△S|≤n−2, every original vertex a satisfies either 2a∈U or 2a=s+t−u for some three observed sites. In the latter case the loop 2a is absent. Let D consist of the other vertices b with a+b observed. At least two such neighbors remain, since at most n−2 of the n incident sites were deleted. Writing e=|D|, n−e deletions were already spent on the incident sites, leaving at most e−2 deletions. The e(e−1)/2 sums b+c of distinct vertices in D are pairwise distinct and disjoint from all incident sites by B₂, and their number exceeds e−2. Some b+c survives, giving 2a=(a+b)+(a+c)−(b+c).

Form the finite candidate list of all integer halves of observed sites and all integer halves of s+t−u over U. Among its n-element B₃ subsets, exactly one has pair-sum distance ≤n−2 from U by the distance theorem. This gives a finite decoder, with no efficiency claim. Conversely the two extremizers have a common pair-sum intersection at distance n−1 from each, so n−1 errors cannot guarantee uniqueness. The known-cardinality assumption matters: the adjacent codeword obtained simply by removing one vertex changes only n pair sites.

[verify_pair_sum_code_distance.js](verify_pair_sum_code_distance.js) checks 586,591 pairs of small B₃ sets, including 17,737 one-vertex changes, verifies exact-distance extremizers at n=52,53,54,64,96, and tests the triangle candidate rule under all 455 maximal deletion patterns on a five-point sample. This is a finite structural result; the unrestricted infinite Erdős 41 theorem remains open.
