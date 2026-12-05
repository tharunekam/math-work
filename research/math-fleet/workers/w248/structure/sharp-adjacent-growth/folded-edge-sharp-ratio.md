# Sharp Fibonacci ratios after removing the even edge factor

For every even n≥2 let P_n(z)=Σ g_d z^d be the original signed sphere polynomial for the marked S,T and their inverses in SL₂(Z/n). Write Q_n(z)=P_n(z)/(1+z)=Σ Q_d z^d. The Q_d are the actual counts on the strict side of either marked edge. Then

    F_d Q_d ≤ F_(d+1) Q_(d−1)       for every d≥3.

At each individual d≥3 the constant is sharp on sufficiently large even levels. It follows that the surviving proportion Q_d/(4F_(d+1)) is nonincreasing at every radius d≥2. For example, after cancelling the forced root −1 the consecutive unsmoothed coefficients still satisfy the optimal integral bound. The earlier two-term recurrence for Q alone does not give this sharp one-step ratio.

## Integral words and the two choices of initial sign

First use the projective group with generators s,t,t⁻¹. At even level its marked graph is bipartite by reduction to the sign action of SL₂(F₂) on the three nonzero vectors. Write q_d for the number of x with |x|=d and |sx|=d+1. These are exactly the vertices with no s-initial shortest word. For each admissible initial translation sign e, mark x once and choose its shortest-then-lexicographically-first spelling with alphabet order s,t^e,t^(−e). The spelling starts with t^e. Write μ(x)∈{1,2} for its number of admissible initial signs, so each chosen spelling of x carries weight 1/μ(x). At positive distance these weights sum to q_d. There is exactly one spelling per marked vertex and sign.

The integral shortlex template from sharp-adjacent-growth/golden-debruijn.md and signed-sharp-ratio.md is independent of which translation sign comes first. It forbids ss, opposite adjacent translations and t^e s t^e, the latter because it equals s t^(−e) s. From the first translation onward, every next translation sign is forced by whether an s intervenes. For t-initial words of length d, discard the required first translation and record s as 1 and translations as 0. This gives a two-sheet cover, distinguished by the initial sign, of the no-consecutive-ones words of length d−1.

For d≥3 each integral marked child has two marked parents of length d−1. The right end deletion is the ordinary prefix. At the left end use

* t^e t^e v ↦ t^e v, with the same sign,
* t^e s v ↦ t^(−e) v, with the opposite sign.

In the second case v starts with t^(−e). Under the binary encoding the two maps remove the last or the first bit. Every binary edge lifts bijectively over either endpoint, even when its endpoints have the same binary string.

These maps preserve the **finite marked language**. The prefix remains canonical and belongs to the strict sector by the triangle inequality. Every initial sign available at its endpoint also spells the child after appending the deleted last letter. Hence μ(prefix)≤μ(child). For ordinary left deletion the suffix is canonical by factoriality and starts in a translation, so it belongs to the strict sector by bipartiteness. Its initial sign is unique: an opposite-initial spelling would cancel against the removed t^e and shorten the child.

For the second left deletion put x=t^e s v and z=t^(−e)v. The braid gives sx=t^(−e) s z, and |sx|=d+1 forces |sz|=d and |z|=d−1. Hence z is in the strict sector. Its proposed spelling starts with the preferred t^(−e). Among spellings with this initial sign it is canonical: any improvement must improve the following suffix v. That suffix is already canonical in the original order by factoriality, starts with t^(−e), and remains canonical when this initial translation is given priority. Indeed among two legal words with the same first translation, at their first difference one word has s and the other has its uniquely determined translation. Their relative order is independent of translation priority. The endpoint z may also admit the other initial sign; the weighting argument accounts for exactly this possibility.

## A monotone incoming allocation

For k=d−2 let the binary de Bruijn graph have vertices of length k and edges of length k+1, with a unit on each edge divided between its prefix and suffix. Take the balanced allocation at e2fd9c27c0116ddcdb376c1cb6a9da0801033fc2. Its common load is r=F_(d+1)/F_d. There is an additional property: whenever 0u and 1u are both legal incoming edges at u, the share assigned to u by **0u is at least the share assigned by 1u**.

For k=1,…,5 the verifier checks the shares in exact arithmetic, using the archived rational allocations through k=4 and the closed formula at k=5. For k≥6 write u'=u with its last letter removed. The prefix shares on the two edges are f(0u')P and f(1u')P with the same transition probability P, because their last two letters are the same. In the notation of golden-debruijn.md, f(v)/h(last v) differs by at most (k+2)q^(2k+1) from

    (3/10)h(first v) + (φ−indeg(first v)) S(v),    q=1/φ.

The alternating recurrence for S gives q−q²≤S(v)≤1 for every nonempty v. Thus the approximation at 1u' minus that at 0u' is at least

    −3q/10 + q S(1u')+q² S(0u') ≥ q−q²−3q/10 > 9/208.

Here 8/13<q<5/8 and q−q²=2q−1. Both errors together are bounded by 16(5/8)^13<9/208. Therefore the prefix share on 1u is larger, which gives the required incoming comparison for the complementary shares.

## Counting each actual vertex only once

Lift the allocation to the sign-marked integral words. Each retained parent of multiplicity μ receives its balanced capacity r divided by μ; all absent parents have zero capacity. For a retained edge whose child has multiplicity μ_c, demand its two endpoint shares divided by μ_c. The prefix share is covered since μ(prefix)≤μ_c. The folded suffix share is covered unless the suffix has multiplicity two and the child has multiplicity one. Ordinary left deletion cannot have a double parent.

Consider such a deficit at a doubled marked suffix v with preferred sign h. Its sole possible fold of the second kind is the incoming binary edge 1u. It is short by at most half of that edge's suffix share. At the same marked parent the ordinary incoming edge 0u would spell t^h v. Because the parent has a shortest spelling starting with t^(−h), this edge is absent. Its unused suffix capacity is half of the 0u suffix share, enough by the preceding comparison. Each marked parent needs this credit at most once. The two choices of initial sign are different vertices in the covering word graph, and the argument uses only the suffix share of its specified missing edge. Summing all covered demands gives

    q_d ≤ r q_(d−1).

This holds for the true projective strict sector. It does not count a doubly spelled point twice. On actual even projective levels 4 through 40 the executable replays 70,090 signed-choice edges, including 2,608 cases in which a single-sign child really needs the double-parent credit.

## Signed lift and positive correction

For n>2 use the exact signed rotation-sector identity at aedae941adf2aaad7d7efaf37d5c33ef008a02d0. Put m=n/2 and let A be the last exponent with positive central sign delay. At even level the only positive delay is two, and

    Q_S(z)−2q_s(z) = −1−z+2z^(A+1)             if A<m,
                      −1−z+z^m+z^(m+1)         if A=m.

For d≥3 the preceding correction is nonnegative. In the ordinary case the only new positive spike is at d=A+1. The two pure marked parents t^(±A) have a unique initial sign and are distinct. Their pure length-(A+1) continuations are missing from the strict canonical language: after the cutoff the pure word either shortens or has an equally short s-initial spelling. Each is a loop in the integral folded word graph with both endpoints the same singleton marked parent, supplying a full unused unit. Neither loop paid a double-parent credit. Even one such unit suffices after doubling the projective count.

If A=m and d=m≥3 the antipode t^m=t^(−m) has just one endpoint and both signs are admissible. Each pure marked child carries weight 1/2 and both its parents have unit weight. The two edges therefore leave one whole unused unit in the projective estimate, paying the new signed spike one. At d=m+1 the preceding spike already has size one and r≥1. The n=4 case has Q=1+3z+7z²+7z³+4z⁴+2z⁵; n=2 has Q=1+z+z². Both pass directly. This proves the asserted signed strict-sector ratio.

Swapping a marked oriented edge by a metric reflection and using bipartiteness gives P=(1+z)Q_S=(1+z)Q_T, so the result holds simultaneously for either original marked edge. At sufficiently large even n the integral signed radius-(d+1) ball injects and the correction spike is still beyond the tested radius, giving Q_i=4F_(i+1) for i=d−1,d. This proves sharpness. The independent signed census over all 512 even moduli through 1,024 gives 20,380 positive-support comparisons, with equality in 9,265.

## Horizontal correction at every odd level

The same comparison gives a bound for the actual signed rotation edge at **every** n≥2. Let E_j count signed vertices x with |x|=|S⁻¹x|=j. Then for d≥3,

    Q_S(d) ≤ [F_(d+1)/F_d] Q_S(d−1) + η_d E_(d−1),
    η_d=1 for 3≤d≤6, and η_d=63/64 for d≥7.

In particular the sharp ratio holds at any odd layer with no horizontal rotation comparison in its predecessor. At odd n=5 the strict projective word t t s t⁻¹ t⁻¹ has a horizontal ordinary suffix, so the even proof's closure hypothesis genuinely changes.

Start by using the two sign-marked words only for points in the projective strict sector. The prefix argument and folded braid argument already prove strictness of their respective parents without parity. In ordinary left deletion the suffix y is canonical, has a unique translation-initial sign h by cancellation, and cannot have |sy|=|y|−1: an s-initial shortest spelling would contradict its s-first canonicity. It is either strict or horizontal. If horizontal, charge just the potentially uncovered suffix share to y. There is at most one such edge per horizontal vertex, namely the child t^h y, because h is unique and the other data of its chosen spelling are fixed by the vertex. The previous double-parent payment concerns strict folded parents and is disjoint. Thus if e_j is the projective horizontal count, the error costs at most η_d e_(d−1). At k=d−2≥5 the outgoing share on every integral binary edge is at least 1/64 by the interior estimate of 2741af0dbefac355d9ad0ae64ad8ae917ef9adca (the approximate lower bound 3/40 minus 7(5/8)^11 exceeds 1/32 and q>1/2). Its complementary suffix share is at most 63/64.

For the exact signed correction let δ_k=2 up to A, one on A<k≤B and zero thereafter, with w_k the number of exponents at cyclic distance k. At odd n the signed corrections of the strict and horizontal sectors are respectively

    c(z)=Q_S(z)−2q_s(z)=−1−z+2z^(A+1)+2Σ_(A<k≤B) z^k,
    E_j=2e_j−2w_j 1_(A<j≤B).

If A<j≤B, the w_j pure projective endpoints at that distance really are horizontal and none can take an anomalous ordinary child. Their unique translation sign continues to the next pure exponent. Within the one-delay range this next exponent is horizontal, after the range it is shorter or has an equally short s-initial spelling, and at odd wrap it is already shorter. Thus the actual number available for an error charge is at most e_j−w_j, exactly E_j/2. For every other j the error already doubles to at most η_d E_j.

For d≥3 the only new positive correction that may exceed r c_(d−1) is the spike at d=A+1, of size at most four. Both pure parents t^(±A) are strict and single-sign, and their pure continuations cannot be strict canonical words, by the same one-delay, zero-delay or wrap distinction. Their two completely unused loops supply two full projective units. They concern strict parents, so none was charged as a horizontal error or to a double parent. Doubling pays even a spike of four. This proves the displayed inequality with the original signed E.

The executable reconstructs the signed and projective distances directly through odd n=45. It checks the horizontal inequality on 332 occupied positive-index signed comparisons across 527,208 actual signed vertices. In this finite range even the error-free signed comparison holds; the general odd theorem is the inequality with E above. The all-level four-generator adjacent-unimodality question remains open.
