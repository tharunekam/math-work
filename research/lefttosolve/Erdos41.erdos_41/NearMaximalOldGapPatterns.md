# Near-extremizers for initial positive old gaps

Let H=2N+δ, with δ=0 or 1, and U={N+1,…,H}. Fix a deficit k≥0 and assume H≥10,000(k+1)². For any modulus m≥1, the sets G⊆[1,H] of size ⌈H/2⌉−k that occur as the positive quotient gaps of an ordinary B₃ row have the following complete description.

* Every subset of the odd sites obtained by deleting exactly k odds occurs.
* All other possibilities take a subset S of the integer interval [0,2k+3−2δ], add N−s for s∈S to U, remove the corresponding doubles 2N−2s, and remove a further k distinct upper sites E disjoint from those doubles. A candidate so obtained occurs if and only if its unordered Schur triples u+v=w form a matching, meaning no gap is used in two distinct such triples. Positivity and the forced deletions already exclude u=v.

In particular, for each fixed positive k, the number of distinct realizable patterns at deficit k equals
$$
 c_\delta\binom Nk+O_k(N^{k-1}),\qquad c_0=5,\quad c_1=3 .
$$
At deficit zero AllExtremalOldGapProfiles.md gives exactly five or three patterns without an error term. All the constructions can use finite integer rows regardless of the modulus.

## The small-minimum alternative

Write L=|G|, g=min G and T for the maximal number of actual A sites in a length-H quotient window of one residue. The coarse padding estimate (T−1)L≤4H gives T≤9, since L≥H/2−k and H≥10,000(k+1)². Ordered-anchor padding (AllHeightOldGapExtremum.md) gives
$$
 T(H/2-k)\le 2H+T(T-1)+2\binom T3 .
$$
If T≥5 the right-hand error is at most 240, and (T/2−2)H≥H/2>9k+240, a contradiction. Thus T≤4. Each old d has at most four ordered Schur decompositions and at most four pairs x,x+d in G.

Let f be the zero-extended indicator. Suppose 4g≤H. On [g,H+g] the number of holes in f(x)+f(x−g) is at most Z=2k+5, and there are at most four double hits. The first g-block misses at most Z sites and the third misses at most E₀=2k+9 sites by the alternating rule. If g>E₀, choose an old w∈[3g,3g+E₀]. Before deletions, the first g-block has at least g−1−E₀ ordered decompositions of w. Removing its holes destroys at most 2Z. Comparison with the upper bound four gives g≤6k+24; the smaller g also satisfy this bound.

The defect-free interval after removing at most E₀ failures from [g,H] has length at least (H−8k−32)/(2k+10)≥500(k+1). Thus it agrees with a 2g-periodic, density-half pattern. Put X=250(k+1). Every old shift d≤X must interchange this pattern with its complement: any intersection would produce at least floor(X/(2g))≥5 pairs with shift d. The complementary shifts are a coset of its stabilizer, of size dividing g. A proper divisor would imply |G∩[1,X]|≤X/4+g/2. Summing the rule on [g,X] instead gives |G∩[1,X]|≥(X−g+1−Z)/2, a contradiction since X>4g+2Z. Hence the stabilizer is the group of even residues, and only odd d≤X are old.

For each Y with all old sites through Y odd, there are at most ceil((g+Z)/2)≤4k+15 missing odds through Y. Any even w with Y<w≤min(H,2Y−16k−72) has at least 8k+36 ordered decompositions into positive odds ≤Y. At most 8k+30 are lost, leaving more than four. Thus its membership is impossible. Starting from X>16k+72 one obtains the all-odd conclusion through H. The resulting pattern has exactly k missing odd sites.

## The upper-half alternative

Assume g>H/4. A low old d≤N injects into a missing upper value 2d. Hence the other missing upper sites form E of size exactly k. Write low values as N−s. If a low d is even then at least floor((s+δ)/2) pairs u,u+d are available in the upper odd sites. At most 2k of those pairs can be lost to E. The old-shift bound four gives s≤4k+9 for every even low.

For an odd low d=N−s choose even c in [N−floor((s−1)/2),N−(4k+10)]. Such c are absent by the preceding estimate, so 2c is old unless in E, while 2c−d is an upper odd and also old unless in E. If s≥16k+39 the interval contains at least 2k+5 even choices. After removing at most 2k spoiled pairs, the bound four fails. Hence every low has s≤16k+38. In particular all forced upper holes are ≥2N−32k−76, and all old lower values are within O(k+1) of N.

Any unordered Schur relation in G has its two summands in [N−r,N+r+1] for r=16k+38 and its output in [2N−2r,2N+1]. Distinct relations cannot share the output: the corresponding intermediate vertices of its actual gap arc would give a positive old quotient gap of at most 2r+1, below g. Similarly two relations sharing a summand cannot have distinct third vertices on the same side of its actual arc. Third vertices on opposite sides would give a global old quotient gap W between 3N−3r and 3N+3r+3. Every site of J=[N+2r+2,2N−2r−2] is old except possibly for E. For each u in [N+5r+5,2N−5r−5], both u and W−u belong to J. This supplies at least N−10r−9−2k ordered decompositions of W, exceeding 12 under the height assumption. Its endpoint span is ≤2mH and contains at most 2T actual vertices of its residue, so the triangle fact allows at most 2(2T−2)≤12. This proves the matching condition.

Finally, fix a low d=N−s. For 1≤i≤s+δ the upper site N+i cannot be a forced hole. Whenever s−i is odd, its sum with d has the odd upper value 2N+i−s and cannot be a forced hole either. The number of such pairs before the E deletions is floor(s/2)+δ. Input sites near N and output sites near 2N occupy disjoint intervals, with distinct entries in each interval, so deleting k sites spoils at most k pairs in all. Since d occurs in at most one Schur triple, floor(s/2)+δ≤k+1. Hence s≤2k+3−2δ.

Conversely, matching Schur triples and two-point blocks on the leftover gaps realize every candidate passing the stated test, exactly as in AllExtremalOldGapProfiles.md. These candidates have the specified cardinality by construction.

## Counting the profiles

There are binom(⌈H/2⌉,k) all-odd candidates. For fixed k, all possible low-offset sets S form a bounded family. Before the additional E deletions, every Schur relation is supported in two fixed-width boundary neighborhoods of N and 2N, with width depending only on k. Deleting a site outside the neighborhoods cannot change any such relation. If E avoids these neighborhoods, a new profile can be realizable only when the undeleted equal-cardinality pattern is itself a matching profile. Conversely any such pattern stays realizable after these deletions. By the exact equality classification, there are four upper-half choices for δ=0 and two for δ=1. Each gives binom(N,k)+O_k(N^(k−1)) different E choices outside the neighborhoods. For a fixed S, at most O_k(N^(k−1)) choices of E meet a neighborhood. Distinct (S,E) give distinct profiles because the lower sites fix S and the remaining upper holes fix E. The odd alternative is disjoint from the upper-half alternatives at these heights. This proves the stated asymptotic count.
