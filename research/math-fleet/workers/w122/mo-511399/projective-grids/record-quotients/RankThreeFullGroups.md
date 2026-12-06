# Complete rational groups of the 34 order-eight record curves

This proof removes the remaining generator-subgroup qualification from the 102-vertex positive-input calculation. Every source curve in the pinned ℤ/2 × ℤ/8 table has rational rank exactly three, and its three listed generators together with torsion generate its full rational group. The full dual-isogeny preimages from the earlier descent therefore equal the full rational groups at both other split vertices. Combining with the all-height destination and origin tests gives zero positive integral inputs on all these rational isomorphism classes. The source numbering below begins at zero. Authors and original generators are recorded in the unchanged Dujella table.

## Local images and the three Cassels pairings

Translate the roots to (0,p,q), 0<p<q. Full rational two-torsion gives Kummer coordinates (x,x−p,x−q), taken up to squares. At a torsion point replace its zero coordinate by the product of the two nonzero root differences. The global classes are supported at the real place and primes dividing 2pq(q−p). At a good odd prime the local image is the unramified subgroup. At each odd bad prime the local quotient has four elements, and at 2 it has eight. This follows from the local multiplication-by-two formula and the four rational two-torsion elements. The verifier samples explicit points and retains witnesses until it spans exactly these sizes. A candidate abscissa gives a local point when the three branch differences have square product. The real condition is x≥0, with the remaining two signs equal. Intersecting the orthogonal equations over the two-element field on both global square classes bounds the rank by the surviving dimension minus two. The finite factor lists are checked by division and primality.

Thirty of the sources give upper rank three directly. Source 6 has upper rank five, and its first isogenous split neighbor has upper rank three. The remaining cases, sources 4, 10 and 30, have a seven-dimensional 2-Selmer group. The accompanying positive Gram matrices give rank at least three throughout.

Use the explicit tangent-conic formula of J. W. S. Cassels, *Second descents for elliptic curves*, J. Reine Angew. Math. 494 (1998), 101–127. A modern account of the formula and good-prime criterion is given by Z. Wang and S. Zhang, [section 2.3](https://faculty.hfut.edu.cn/_resources/group1/M00/00/1A/rB_zR2jNVJiAaCXKAAPoM5DIidI843.pdf). Write a covering as d_i u_i²=(x−e_i)t². The conic omitting i uses the difference of the other two equations. Cassels pairs its rational tangent form L_i against d'_i by the local Hilbert symbol. Rational constant multiples of the tangent forms give the same global pairing by reciprocity. Rational points lie in the kernel of this alternating pairing. A single nonzero pairing on the seven-dimensional group reduces its rank bound by two.

| Source | First Selmer triple | Second Selmer triple | Places with negative local symbol |
| --- | --- | --- | --- |
| 4 | (1,10,10) | (1,55,55) | 2, 5, 11 |
| 10 | (13,1,13) | (10256424649,10256424649,1) | 61, 2861, 3457 |
| 30 | (26,1,26) | (949153,949153,1) | 949153 |

Both triples in each row satisfy every Selmer equation. In row 4 use L₂=u₁−√q t and L₃=A u₁−10B u₂−p t. Here A=3255235599, B=726343856 and A²−10B²=p. In the other rows use L₁=u₂−√(q−p)t and L₂=u₁−u₃. These come from the rational conic point (√(q−p),0,1) and the point at infinity (1,1,0). All other factors pair with the trivial square class. The finite receipt records local x at every bad prime. The code checks the local square classes, lifts all required roots at controlled precision, and tries all eight sign choices, retaining nonzero tangent evaluations with enough precision to know their unit square class. It repeats at a second abscissa. The real factors are trivial because the second triples are positive.

At a good odd prime the conic, its rational point and the displayed primitive tangent have smooth reduction. If a primitive local point reduces off the tangent, the evaluation is a unit. At the contact point the tangent cuts twice the smooth point, giving even valuation. The coordinate omitted from that conic cannot be the only unit of a primitive solution because the branch differences and all d_i are units there. This accounts for all unlisted primes. Thus the three displayed products are all minus one, proving the three remaining rank bounds.

## An explicit lower height for every nontorsion point

All source models satisfy gcd(p,q)=1. At any odd bad prime l exactly two roots collide. Translate that pair to 0,A with s=v_l(A)>0; the third root B is a unit. An integral translation changes both the primitive homogeneous abscissa pair and its duplication output by an integral unimodular linear substitution, preserving their simultaneous valuations. For an abscissa (X:D) put t=min(s,max(0,v_l(X/D))). The valuation of the common factor in the duplication pair

    ((X²−AB D²)², 4XD(X−AD)(X−BD))

is 2t, and the next truncated valuation is min(2t,2s−2t). For 0<t<s compare 2t with s in the numerator. At equality the numerator has valuation at least 4t and the denominator exactly 2t, so the next truncated valuation is s. For t=s the common valuation is 2s and the next truncated valuation is zero. For t=0 the numerator is a unit. Therefore the discounted infinite sum of successive common valuations is exactly t(2s−t)/(2s): substitution verifies the recurrence and its bounded solution is unique. For 8 times any point the allowed t are multiples of gcd(8,2s). The verifier uses the largest possible value of that elementary quadratic at each place.

At 2 translate the colliding pair to 0,A with b=v₂(A)≥2, and take the other root B odd. For odd X or even D the numerator is odd. Otherwise, with t=v₂(X)>0 and D odd, 2t≠b gives numerator valuation at most 2b. If 2t=b, the denominator has valuation b+2≤2b. Thus the entire discounted common valuation is at most 2b/3. At other finite places both coordinates are primitive after duplication. The real identity component of 8P satisfies Z≥q and the archimedean lower multiplier established in the companion is ((q−p)/q)². Consequently

    ĥ(P) ≥ [½ log q − ⅓ log(q/(q−p)) − (b/3)log 2
             − ½ Σ_l max_t {t(2s_l−t)/(2s_l)} log l] / 64.

The same expression holds with 8 replaced by any positive even power of two and the corresponding t divisibility. Directed rational logarithm bounds give positive certified minima on all 34 curves. The verifier also tests the other powers of two and chooses the strongest certified bound.

## Index and saturation

Write μ for that positive lower bound, and H for the three-generator Gram matrix. In the full rank-three height lattice, open balls of radius √μ/2 around lattice points have disjoint interiors. Their volume gives covolume at least πμ^(3/2)/6, so the index of the free generator subgroup is strictly below 2√det(H)/μ^(3/2). Hadamard and upper interval bounds on the three diagonal entries give a fully explicit integral prime bound for each row.

The existing exact halving test checks all seven nonzero coefficient directions modulo two with every rational torsion translate. None admits a half. For each odd prime l up to the index bound, reduce the generators at good primes t different from l. If the group order is N with l dividing N, the points (N/l)G_i give a linear map on the three coefficient residues. Any coefficient vector of a rational l-division relation lies in its kernel. The verifier represents those images in one or two independent finite elliptic l-torsion directions and reduces the accumulated rows modulo l. Three independent rows exclude every nonzero division direction. All rational torsion has order prime to l.

The order search uses Hasse's interval, the known divisor 16 from good reduction of rational torsion, and actual orders of sampled points. The independent order check factors each proposed N, computes exact orders of additional finite points and takes their least common multiple with 16. It requires the proposed order to be the unique multiple of that divisor in Hasse's interval. Each retained prime also checks the claimed torsion coordinates by raw group arithmetic. The 34 computations test 15,231 source/prime pairs. The ordered records use 45,693 auxiliary-field witnesses, all at primes at most 2,191,171. The per-source receipt records the bad-prime witnesses, height and index bounds, number of tested saturation primes, final auxiliary prime and SHA-256 of every ordered good-prime and matrix row. The standalone verifier deterministically reconstructs and checks that entire list.

Run `node verify-rank-three-full-groups.mjs DIRECTORY` using the same pinned source pages as the all-heights verifier. This is a computational arithmetic proof with replayable exact certificates.
