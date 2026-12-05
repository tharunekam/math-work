# Sharp consecutive Fibonacci ratio for every true signed principal sphere

For every original modulus n≥2, with the two marked generators and their inverses, let g_d be the number of elements at **exact** signed word distance d. Then

    F_(d+1) g_d ≤ F_(d+2) g_(d−1)       for every d≥4.

For projective sphere sizes h_d the same inequality holds already for d≥3. The ratio on the right is best possible at each individual radius: taking n sufficiently large retains the integral ball, where h_d=2F_(d+2) for d≥2 and g_d=4F_(d+2) for d≥3. In particular the fraction g_d/(4F_(d+2)) of the integral signed sphere retained in a principal quotient is nonincreasing over ALL d≥3. This concerns consecutive, unsmoothed, unweighted ranks at every level and every radius, including the middle and terminal layers. It improves the universal two-term recurrence bound to the sharp consecutive ratio. A sequence with this bound may still first decrease and subsequently increase, so the full question of a single turn is open.

## Projective language and the balanced deletion comparison

Write s,t for the standard projective generators, s²=1, and choose shortest-then-lexicographically-first words with s first. The canonical language in every quotient is factorial: replacing a subword by a shorter or lexicographically earlier spelling would improve the whole word. It is contained in the corresponding integral canonical language. Consecutive s, inverse translations and the triples t^e s t^e (e=±1) are forbidden; the last has the equally long earlier spelling s t^(−e) s.

These are all the integral restrictions. In PSL₂(ℤ)=C₂*C₃ put a=s, b=st, L=ab=t, R=ab⁻¹=s t⁻¹ s. Each translation sign has the form a^u V a^u, with (u,V)=(0,L) or (1,R). Consecutive translations of a legal word have the same sign when adjacent and opposite signs when separated by s. Thus internal a factors cancel in pairs and the complete product is a^E W a^J, with W a positive string of L,R. Its reduced free-product spelling records the ordered b signs and whether it begins or ends with an a. This recovers all translation signs, all interior s placements, and the two boundary s choices. The empty and lone-s cases are separate. Distinct legal candidates therefore never coincide, and since every integral canonical word is a candidate, every such candidate is canonical.

At lengths k≥2 the integral words project two-to-one onto the no-consecutive-ones binary words, by recording s as 1 and either translation as 0. Each binary word has a translation, and its first translation sign fixes the rest. Each binary edge of length k+1 lifts bijectively over either endpoint since its prefix and suffix both contain a translation. The balanced endpoint allocation of golden-debruijn.md therefore lifts to the projective integral word graph, giving common load r=F_(d+2)/F_(d+1) on the (d−1)-words at d≥3. Restrict the endpoints to the h_(d−1) canonical finite words. Each of the h_d finite words has both endpoints present, supplying one unit. In addition every **missing** integral d-word whose prefix and suffix are present supplies one full unused unit. If J distinct missing words with this property are specified, the quantitative comparison is

    h_d + J ≤ r h_(d−1).

This includes pure translation loops in the de Bruijn graph, where the two endpoints are the same word. No arbitrary tie-breaking in the finite group enters the counting estimate once the fixed shortlex order is chosen.

## Transfer across the signed center at all spike positions

For n>2 put m=⌊n/2⌋ and use the signed central-lift two-cutoff theorem at c6c18b6bbd86f4715256e2c8d8b6f50f6e4555a4, also detailed for the edge sectors at aedae941adf2aaad7d7efaf37d5c33ef008a02d0. At the pure projective exponent k, 0≤k≤m, the extra distance of the other signed lift is δ_k=2 for k≤A, 1 for A<k≤B and 0 after B. A positive delay gives |t^k|=k and only pure shortest spellings. A zero delay allows a shortest spelling containing s, unless the exponent already shortens. To see why an alternative spelling can be chosen s-initial, cyclically move its initial translating block to the end: that block commutes with its endpoint ±T^k, preserving product and length. At positive delay this argument applied to the shortest delayed lift gives |s t^k|=k+δ_k−1; the reverse inequality follows by prepending a suitably signed rotation. These facts hold with either exponent sign. All nonparabolic projective points have two lifts at the same distance.

Except for an even antipode at B=m, the exact difference of polynomials is

    g(z)−2h(z) = −1−2z−z² + 2z^(A+2)+2z^(B+1).

It follows by telescoping the shifts of the two pure exponents at each k>0 and the one at k=0. At an even level there is no delay one by bipartiteness. In the exceptional case A=B=m for even n, the antipodal sign pair counts once and the last two terms instead become z^m+2z^(m+1)+z^(m+2). Thus c_j=g_j−2h_j is nonnegative for j≥3. In proving g_d≤r g_(d−1) with d≥4, only a positive c_d needs attention.

* At d=B+1 in the ordinary case, both pure projective parents t^(±B) are present and their translations in the same direction are missing. Beyond the cutoff a shorter spelling or an equally short s-initial spelling takes their place. If B=m is odd, wraparound itself shortens the continuation. These two distinct missing pure loops give J≥2, paying up to four signed units. For d≥4 the indicated parents are nonempty and distinct.
* At d=A+2 with A<B, the level is odd. The two words s t^(±(A+1)) are absent because δ_(A+1)=1 makes their actual length A+1. Each prefix s t^(±A) is canonical: it has length A+1 by δ_A=2, it starts with the earliest letter, and stripping that letter leaves the unique pure shortest spelling t^(±A). Each suffix t^(±(A+1)) is also canonical since the delay is positive. These two missing edges give J≥2 and pay even the double spike of four when B=A+1.
* If A=B<m or A=B=m at an odd level, the second ordinary spike at d=A+2 has size two, already covered by r times the preceding spike of two. This uses d≥4, so the preceding correction is free of the initial negative coefficients.
* At an even antipode A=B=m, one of the two pure length-m spellings is missing at d=m, while its pure parent and suffix coincide and are present. At d=m+1 the retained pure antipodal parent loses its next pure continuation, giving another full unused projective unit. Doubling pays the spikes of one and two respectively. At d=m+2 the preceding spike of two covers the final one. Only steps with d≥4 enter the comparison.

At all other d, c_d=0 and c_(d−1)≥0. Combining the allocation with these cases proves the stated signed inequality. For n=2 the full sequence 1,2,2,1 followed by zeros checks it directly.

By iteration g_j F_(i+2) ≤ g_i F_(j+2) for every j≥i≥3. In particular the normalized loss relative to the integral growth is globally monotone, even beyond the injectivity or power-saving prefixes. On the full original census n=2,…,1024 every consecutive comparison passes by exact integers, and 17,740 are equalities within the positive support. The numerical table is a check on the proof and is unnecessary for its all-level scope.
