# Consecutive regular orders from multiplicative subgroups

Fix an odd integer s ≥ 3. Suppose q is an odd prime power with q ≥ 3s+1 and every b in 1,…,s−2 dividing q−1. Put k=q−s. Every integer N in

    (k+1)q ≤ N < q²

is the order of a simple k-regular graph with no four-cycle.

Write N=tq+r where 0≤r<q. Then k+1≤t≤q−1. If r≤t, use the ordinary rectangle on t columns proved in ODD_PRIME_BANDS.md. Otherwise let j=r−t and b=q−1−t, so 1≤j≤b≤s−2. Reserve column 0 for j partial points and omit from the multiplicative group its subgroup H of size b. Such an H exists since the multiplicative group of a finite field is cyclic. Its complement T consists of t full old columns.

Take j distinct constants C in H. The involution x↦C/x preserves H and T. It has at most two fixed elements, the roots of x²=C. If b is even, t is even, hence t≥k+2 since k is even. At least k old columns have a distinct mate. If b is odd, squaring is a bijection on H, so at least one fixed point lies in H. At most one lies in T and t−1≥k again. For every C choose k/2 pairs in T. The corresponding spare column point is (0,−C/2). Its two affine neighbor endpoints from every selected pair already form an affine edge. The switch described in ODD_PRIME_BANDS.md preserves the degree of all old endpoints and gives the new vertex degree k. Different C use distinct old endpoints.

Choose the center pairs and, for odd t, a center triangle disjoint as column edges from the j partial matchings. The forbidden graph has maximum degree j. An independent triple exists by greedily avoiding at most 2(j+1) vertices after two choices. For even m=t or m=t−3 remaining vertices, the graph of allowed center pairs has minimum degree at least m−1−j≥m/2. Here t≥q−s+1≥2s+2, m≥2s−1 and j≤s−2. A perfect matching follows by alternating along the Hamilton cycle supplied by the longest-path argument in ODD_PRIME_BANDS.md.

The union of the partial and center reservations has maximum degree at most b+2. Start from the complete graph on T and delete h=t−1−k degrees, preserving the reservations. If h is odd then t is even, so first delete a perfect matching. Delete successive Hamilton cycles to account for the even remainder. The unused graph outside the reservations always has minimum degree at least

    t−1−(b+2)−h = t−s−1 ≥ t/2,

since b+h=s−2. The same Hamilton argument therefore supplies every deletion. The resulting k-regular column graph contains all reserved edges. Lift it and perform the disjoint column-pair and special-column switches. All inserted edges belong to the affine host, and the center operations contribute degree k to each of the t new centers. This realizes exactly tq+t+j vertices.

## Consequence for odd square-band parameters

For each fixed odd c≥3 take q≡1 (mod 60) an odd prime power, with q sufficiently large in terms of c, and put k'=q−c−4. Take s=7 in the theorem. Each integer from 1 through 5 divides 60. At degree q−7 the lower endpoint (q−6)q is at most (q−3)², and the upper endpoint q² exceeds (q−1)². Since k'≤q−7 is even, even-factor descent preserves each order at degree k'. The registered interval [(k'+c+1)²,(k'+c+3)²) is exactly [(q−3)²,(q−1)²).

For even c≥2 the unrestricted-prime construction in ODD_PRIME_BANDS.md already applies. Thus for every fixed c≥2 one obtains the full registered band at degrees parametrized by primes in a fixed arithmetic progression. This leaves open c=1 for the odd-prime construction and the original quantified missing-order question.

## Finite verification

At q=61 and k=54, subgroup_rectangles.py constructs the 15 exceptional full-center-plus-partial-point graphs for all b=1,…,5 and j=1,…,b. One check rules out repeated noninitial endpoints of two-step walks. A second independently counts intersections of neighborhoods of every pair of distinct vertices. The output gives the SHA-256 of each complete edge list.

## Removing the congruence restrictions with square classes

For c=3 it suffices to take q≡1 (mod 5). For every odd c≥5 the conclusion holds for every sufficiently large odd prime power q. Together with ODD_PRIME_BANDS.md this supplies an unrestricted field order for every even c≥2 and every odd c≥5.

To prove these refinements it suffices to cover (q−6)q≤N<q². At the prescribed degree q−s use s=7 for c=3 and s=9 for odd c≥5. In the second case descend from degree q−9 to q−c−4 at the end. Assume q≥29. The old column count always has t≥q−6, so the number b=q−1−t of omitted nonzero elements ranges between 0 and 5. The dense-complement proof above still applies, since t≥q−6≥23 and b+h=s−2≤7.

For a nonsquare C the involution x↦C/x has no fixed points. Removing a set of b coordinates leaves at most b unmatched old columns. If two omitted elements are interchanged it leaves at most b−2 unmatched. The available slack is t−k=s−1−b. Thus for 2b≤s−1 one may use any b distinct nonsquares. All that remains are these cases, where g is a generator of the multiplicative group.

| s | b | Omitted coordinates | Choice of constants |
| --- | --- | --- | --- |
| 7 | 5 | Subgroup of size 5 | Its five elements |
| 7 | 4 | g raised to exponents 0,2,1,5 | The four products of one even-exponent and one odd-exponent omitted element |
| 9 | 5 | g raised to exponents 0,2,1,5,9 | Any five of the six products of one even-exponent and one odd-exponent omitted element |

In the last two rows the exponents of the products are 1,3,5,7, and additionally 9,11 in the last row. These are distinct modulo q−1 and odd, so they give the required number of different nonsquares. Their paired omissions give b−2≤t−k as required. The first row is the sole use of divisibility by 5 and applies to c=3. All remaining column operations coincide with the subgroup construction. The registered lower bound is (q−3)²=(q−6)q+9 and the upper bound is (q−1)²<q².

Running `python subgroup_rectangles.py --square-class-examples` independently verifies the 15 mixed orders at q=31,k=24 and the 15 at q=29,k=20. Here 30 is indivisible by 4 and 28 by 5, so the examples directly exercise the relaxed hypotheses.

## The final two offsets at c=3

The remaining condition 5∣q−1 can also be dropped. Fix q≥29 odd and k=q−7. Only b=5, t=q−6=k+1 needed divisibility by 5. Write g for a generator and omit B={1,g,g²,g³,g⁴}. For C=g³ or g⁵ there are two disjoint pairs of omissions with product C. The exponents are (0,3),(1,2) for g³ and (1,4),(2,3) for g⁵. These constants are nonsquares. There is at most one unpaired old element. At C=g⁴ the omitted set is invariant under inversion about C and one of the two fixed points lies in B. Again at most one old element is unpaired. These three constants handle j=1,2,3.

For j=4, insert the same three partial points and add the pole. Reserve a center triangle and pair all remaining columns, avoiding every partial matching edge as before. In every center pair remove k−1 cross edges instead of k and join both centers to the pole. Use k/2 six-cycles for the center triangle but leave in place one of the alternating edges between its first two columns. Their centers each receive k−1 old neighbors; join these two centers to the pole. The third receives k old neighbors. The pole has (t−3)+2=t−1=k neighbors. These are all edges in the same affine host.

For j=5 the required order is (t+1)q−1. Set m=t+1=k+2. Choose any nonsquare C. The involution a↦C/a has no fixed point on the nonzero field elements. Choose k/2 disjoint pairs and a further nonzero element b. Use as the m full columns 0,b and all paired elements. As column graph take the complete graph minus the perfect matching consisting of (0,b) and all chosen inverse pairs. Its lift has degree k. Delete the one point (0,−C/2). Its neighbors are precisely (a,C/2) on the k paired columns. For each withheld inverse pair (a,d) add their edge between (a,C/2) and (d,C/2). It belongs to the affine host because C/2+C/2=ad, and the corresponding column matching was absent. Each of the deficient vertices receives precisely one new edge. This produces degree k at the required order with no four-cycle.

Consequently every fixed c≥2 has its entire registered band realized at an even degree for every sufficiently large odd prime power q, taking k=q−c−3 for even c and k=q−c−4 for odd c. In particular one gets such a degree for every sufficiently large prime. The c=1 odd-field case and the original existential obstruction at other even degrees remain open here. Run `python subgroup_rectangles.py --unrestricted-three` for the square-field-class obstruction at q=29,k=22, where 5 does not divide q−1. The fifteen mixed-order checks include both new endpoints.
