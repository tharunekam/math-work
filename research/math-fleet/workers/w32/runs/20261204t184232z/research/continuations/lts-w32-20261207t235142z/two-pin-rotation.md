# Two-pin Gaussian rotation collision obstruction (research only)

## Exact scope and theorem

Let w=v+iu in Z[i], gcd(v,u)=1 and u,v of opposite parity. Put q=N(w)>0. Let A0,B0 be finite Gaussian integer sets, m=|A0|, n=|B0|, and form actual planar sets A=bar(w) A0, B=w B0. Write D_A,D_B for the diameters of the unscaled sets, K for the number of actual cross distances (equivalently squared distances). Disjointness is not needed for the inequality.

For any distinct b,c in B0, put delta=b-c, d=delta/gcd(|Re(delta)|,|Im(delta)|), so d is a primitive integral direction. Put h(d)=gcd(|Re(w²d)|,|Im(w²d)|). Then the number T(b,c) of pins a in A0 at which Q(a,b)=Q(a,c), Q(a,b)=N(bar(w)a-wb), is at most

    min(m, 1+floor(D_A h(d)/(q |d|)))
    <= min(m, 1+floor(D_A |d|/q))
    <= min(m, 1+floor(D_A D_B/q)).

For m,n positive the exact palette obeys
    K >= m n² / [m n + sum_{b != c} min(m, 1+floor(D_A h(d)/(q |d|)))].

In the balanced case m=n this implies
    K >= n / [1+(1-1/n)(1+floor(D_A D_B/q))].
In particular D_A D_B < q forces K >= n²/(2n-1) > n/2.
The theorem does not require any pin to be coprime to w. If D_A D_B/q=O(sqrt(log n)), it excludes the requested little-o asymptotic. In raw physical coordinates the ratio D_A D_B/q is diam(A) diam(B)/q². Thus simultaneous sparse diameters relative to the rational period q cannot achieve the root within this rotated-lattice family. This is not a statement about arbitrary CRT constructions, nor about the period of a separate larger auxiliary modulus.

## Proof

For two pins a,a' having the same collision pair b,c, subtract their collision identities. The result is

    bar(w)² (a-a') overline(delta) + w² overline(a-a') delta = 0.

The integer gcd in delta cancels, so the same identity holds with d. The Gaussian integers w and bar(w) are coprime: any common Gaussian prime divides 2v and 2u, hence divides 2 by integer Bezout, and the only Gaussian prime dividing 2 is 1+i, which is excluded by opposite parity. Consequently w² divides (a-a') bar(d). For distinct pins this gives |a-a'| >= q/|d|. This uses the full squared Gaussian divisor, not the earlier one-pin w/gcd(w,a) divisor.

The collision set in a is an affine real line normal to w²d. Its Gaussian lattice direction is the primitive perpendicular to (Re(w²d),Im(w²d)), of length |w²d|/h(d)=q|d|/h(d). To see the stated upper bound h(d)<=N(d), take any rational prime p dividing h. If p does not divide q, multiplication by w² is invertible modulo p (determinant q²), contradicting primitivity of d. All p|q are odd split primes: an inert prime dividing w would divide v and u. For such p=pi bar(pi), w contains exactly one of pi,bar(pi). Since d is primitive it cannot contain both. For p^j|h, the factor of p opposite the orientation in w must occur at exponent >=j in d. Hence p^j|N(d); multiplying over p proves h|N(d). Alternatively the preceding Gaussian divisibility directly gives the required spacing inequality. Ordering the pins on the line and summing adjacent gaps gives the floor bounds, including the case of an empty collision set.

For each a let r_a(s)=#{b:Q(a,b)=s}. Then sum_s r_a(s)=n, and Cauchy gives sum_s r_a(s)^2 >= n²/K. Summing over m pins yields m n²/K <= mn + sum_{b != c} T(b,c), by expanding the squares as ordered pairs. This proves the bound. No assumption about the existence of all possible norm representations enters the proof.

Sharp spacing example: w=2+i, b=1,c=-1; d=1, q=5. Pins a=0 and a'=-4+3i are both on the perpendicular bisector, with separation exactly 5. Their actual squared distances to wb,wc agree. Therefore the per-direction separation cannot be improved in general. This is not a sharp example for the global palette inequality.

## Correlated overlapping supports

Use k separated blocks of three split primes pi_j per block, w equal to their product (one orientation each). Each word in {0,1,2}^k omits exactly one prime per block and a is the product of all the remaining primes. B0 is the conjugate mask multiplied by any of the four Gaussian units. Thus both colors have large overlapping gcds with their appropriate rotation factors, instead of a disjoint support-group construction.

For each p in a block, Q(a,b) is divisible by p exactly when at least one of the two words does not omit its index. This follows by reducing bar(w)a-wb in the two split components, since the unused factors and units are invertible. Each mixed pair therefore has at least two divisible primes per block, and a pair omitting the same index in both words defeats global divisibility by that prime. Across all pairs the computed integer gcd is 2, not 1. Dividing actual coordinates by sqrt(2) makes the squared-distance gcd 1; the raw integer coordinates and raw gcd are preserved in the receipt.

The exact experiment includes all 20 configurations for k=1,...,5 and all units, all disjoint and cardinality 3^k per color. Every palette equals n(n+1)/2, all pins injective; this equality is observed for the selected parameters, not asserted for arbitrary primes or masks. The symmetry B0=unit*conj(A0) explains the upper bound n(n+1)/2 because the labels are symmetric in the two words. It does not alone establish the matching lower bound. The independent expanded coordinate computation verifies the actual labels without multiplying complex coordinates. All 265716 mixed pairs and 3886164 split-prime tests pass. The normalized diameters satisfy D_A D_B<q in all cases, so the new theorem rules out a gain even if different correlated sparse masks in this size regime develop many genuine pin collisions.

The chosen blocks start near 5,100,10000,1000000,100000000; these finite separated blocks do not demonstrate divergence of sum(log p/p). A full asymptotic construction must address that additional requirement, or an alternative mechanism. No root proof, checker acceptance or historical novelty is claimed.
