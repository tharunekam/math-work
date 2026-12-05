# Compact rational targets populate individual late spheres at principal levels

Let g_n(d) be the exact distance sphere for the original signed generators of SL₂(ℤ/n), α=((3+√13)/2)^(1/4), and φ=(1+√5)/2. For every fixed c satisfying

    6/(3 log α+log φ) < c < 2/log α

and every sufficiently large integer n, the **individual** original sphere at d=⌊c log n⌋ has size

    g_n(d) ≫_c n^(6−3c log α) / log n.

The same lower bound holds for the entire tail at or beyond that radius in the longer range 1/log α<c<2/log α. The left endpoint for the individual-sphere statement is 4.356399… and the right endpoint is 6.695887… . For example g_n(⌊6 log n⌋)≫ n^0.62356/log n. The earlier antipodal-translation bound at this radius has exponent 0.41571. The gain comes from a three-parameter family of distinct rational target matrices. All estimates are uniform over prime, composite, even and odd n.

For almost all moduli these same rational targets populate spheres even beyond the universal 6.695887 scale. In a dyadic interval [N,2N], apart from O(N^0.91) moduli,

    g_n(⌊6.70 log n⌋) ≫ n^0.018 / log n.

At ⌊6.72 log n⌋ the corresponding bound is ≫ n^0.003/log n with O(N^0.985) exceptions. These assertions concern the exact signed distance ranks of the question. They leave the ordering of consecutive middle ranks open.

## The integer trace and the parabolic alternative

Let M=A/q have determinant one, where A is integral, det A=q², q>1 is prime to n, M is nonintegral, and ‖M‖₂≤4. Reduction modulo n uses the inverse of q. Take an integral determinant-one word W reducing to M. For a projective equality choose the sign of W first; its matrix norm and action on the upper half-plane are unaffected. With adj the integral adjugate, set

    Δ=tr(W adj A)−2q,       det(qW−A)=−q Δ.

The four entries of qW−A are divisible by n. Thus **n² divides Δ** because q is a unit mod n. There is only one factor of q in the norm cost. If Δ≠0, K=WM⁻¹ has |tr K−2|≥n²/q, whence 8‖W‖₂≥n²/q−2. A spelling of marked length L has ‖W‖₂≤α^(L+1) by the translation-run norm estimate in strict-growing-prefix.md.

If Δ=0, K=I+(n/q)X, with X integral, nonzero, traceless and nilpotent. Integrality of X follows from W adj A≡qI mod n. Nonvanishing follows from nonintegrality of M. In an oriented integral basis beginning with a primitive vector on its kernel, X=mE₁₂ for an integer m≠0. Write P for this change of basis. In the upper half-plane

    P⁻¹ W i = T^(nm/q) P⁻¹ M i.

The real displacement of P⁻¹W i from P⁻¹i costs at most L. Indeed rotations fix i and the displacement from J i to J(i±1) is at most one for every integral unimodular J, using the two integral denominator norms. Also |P⁻¹M i−P⁻¹i|≤272 independently of P. To see this, the bottom row of M has squared norm between 1/16 and 16 by the reciprocal singular values. Thus Im(Mi)≥1/16 and |Mi|≤16. For z=Mi, the exact formula |P⁻¹z−P⁻¹i|=|z−i|/(|c z+d| |c i+d|) has |c i+d|≥1 and |c z+d|≥1/16 (or 1 when c=0). Consequently

    L ≥ min{n/q−272, log_α((n²/q−2)/8)−1}.

This dichotomy applies to every such nonintegral rational target and to both signed lifts of its projective reduction.

## Constructing and separating the targets

Take primes H/2<q≤H which do not divide n. For each coprime pair q/2≤a≤q, 1≤c≤q, take 0≤b<a satisfying bc≡−q² mod a and d=(q²+bc)/a. We use a≥2. Then A=[[a,b],[c,d]] has determinant q², d≤3q, and M=A/q has squared Frobenius norm ≤12<16. The first column is primitive, so q is the exact denominator. There are ≫q² pairs. For instance the standard Möbius inversion count in this rectangle is q²/(2ζ(2))+O(q log q). All q sufficiently large satisfy a common positive lower bound.

For H≈n^θ with 0<θ<1 these matrices may have denominators well beyond the elementary square-root scale for rational reconstruction. Separation here uses the determinant-one constraint twice. Suppose M=A/q and M'=B/r have the same **signed** reduction, with the indicated primes and H<n/6. Write

    Δ'=tr(A adj B)−2qr,       det(rA−qB)=−qr Δ'.

As before n² divides Δ', while |Δ'|≤34qr<n² because ‖M‖₂, ‖M'‖₂≤4. It follows that M(M')⁻¹ has trace two. For q=r the entry bounds 0≤A_ij,B_ij≤3H<n already give A=B. For q≠r the matrices are different since their reduced denominators differ. Put

    X=(A adj B−qr I)/n.

It is a nonzero integral traceless nilpotent. Its image and kernel coincide with a rational line spanned by a primitive column u=(u₁,u₂); therefore X=m u(−u₂,u₁) for a nonzero integer m. Both primitive factors make the scalar integral (or conjugate X into its integral kernel basis). In Euclidean operator norm

    |u|² ≤ ‖X‖₂ ≤ 17H²/n.

The row v=(−u₂,u₁) satisfies vM=vM', since v times M(M')⁻¹ equals v. This common row has denominators dividing both distinct primes q,r, hence is integral. In particular u₁c−u₂a≡0 mod q.

For each q discard any pair (a,c) satisfying this congruence for some nonzero primitive u of squared length ≤17H²/n. No two surviving matrices have the same signed reduction. The number of candidate directions is O(1+H²/n). Each u is nonzero mod q for large H (also follows from primitivity), and its projective line accounts for at most O(q) first columns in the rectangle. This discards O(q(1+H²/n))=o(q²) when H→∞ and H=o(n). Together with the prime number theorem in (H/2,H] and at most log n/log(H/2) excluded prime factors of n, we obtain ≫H³/log H distinct signed target vertices. Passing to projective classes costs at most a factor of two. This argument certifies separation even for H much larger than √n.

## Tails, individual spheres and almost all levels

For 1/log α<c<2/log α choose H=⌊n^(2−c log α)/(32α²)⌋. Then H grows polynomially and is o(n). The parabolic term n/q−272 grows polynomially and the trace term exceeds ⌊c log n⌋+1 for every target once n is sufficiently large. Thus the exterior of the radius-d ball has ≫H³/log H points. The earlier construction multiplied one antipode by small integral matrices, providing only an H² count at the same norm cost.

For an individual rank d, the exterior boundary of B_(d−1) and that of its disjoint counterpart G∖B_d are both contained in the d-sphere. Each side of density ≤1/2 has exterior boundary at least 541/10000 of its size by the proved signed expansion profile. At least one of these two sets has density ≤1/2. Thus it suffices to lower-bound both sizes. The proved integral prefix gives |B_(d−1)|≫ n^(min(c,5.3374)log φ), with bounded cost losses at the endpoint. For c>6/(3 log α+log φ) this exponent exceeds 6−3c log α throughout the stated range. This gives the individual-sphere result.

For the density-one variants fix H=⌊N^θ⌋, 0<θ<1, uniformly for n∈[N,2N]. In the entire above list with q≤H there are O(H³) candidates M before discarding. If a candidate has a word of length ≤c log(2N)+O(1) at a modulus prime to q, the parabolic alternative is impossible at large N, and ‖W‖₂≫N^(2−θ). The four-digit pressure bound in density-one-exact-geometry.md counts at most N^(22.7541c−152+76θ+o(1)) distinct integral endpoints W of this norm and length. Include both signs. For each fixed pair (M,W), the nonzero integer tr(W adj A)−2q has polynomial size, so only N^o(1) different moduli can divide it. The total number of bad (n,M) incidences is bounded by H³ times this word count and the subpolynomial divisor factor.

Any n losing half the ≫H³/log H separated targets contributes ≫H³/log H bad incidences. Hence outside O(N^(22.7541c−152+76θ+ε)) moduli, ≫N^(3θ)/log N separated targets still lie beyond radius ⌊c log n⌋, whenever the exponent before ε is below one. The individual-sphere conclusion uses the same ball and expansion argument (3θ below the ball exponent suffices). The concrete pairs (c,θ)=(6.70,0.006) and (6.72,0.001) give exceptional exponents before ε of 0.90847 and 0.983552. The assertions persist among primes with relative density one. If simultaneous protection of **every** candidate is desired, omit the averaging step and add 3θ to the exceptional exponent.

## Mutually distant target vertices

For every 0<θ<1/2 every sufficiently large principal group also has an explicit set of ≫n^(3θ)/log n signed targets such that

    distance from the identity ≥ ((2−θ)/log α) log n − O(1),
    distance between distinct targets ≥ ((2−2θ)/log α) log n − O(1).

This gives a packing in the actual signed metric with centers already in the displayed outer tail. Both bounds hold simultaneously, even after projecting the target set to the projective metric. Start with H=⌊n^θ⌋. Remove repeats under rational right multiplication by SL₂(ℤ), keeping one element of each equivalence class. A class in this compact matrix set has at most an absolute constant of members, since any integral right multiplier has norm ≤16. For two different representatives M_i,M_j, the nonintegral rational determinant-one matrix D=M_i⁻¹M_j has norm ≤16 and denominator Q≤H² coprime to n. The same trace proof with norm bound K₀ gives the bound (n²/Q−2)/(2K₀) for the norm of any nonparabolic representative, and the parabolic cost n/Q−K₀²(1+K₀²). Here K₀=16 and n/H² grows polynomially. The formula for the displacement follows verbatim from Im(Di)≥1/K₀² and |Di|≤K₀². Applying these alternatives to the signed distance between reductions, with either projective sign, proves the separation. For example, θ=1/10 gives ≫n^0.3/log n targets at distance ≥6.3610 log n−O(1) from the identity and ≥6.0262 log n−O(1) from each other.

The standalone integer replay exercises both trace branches and actual collisions among the compact rational matrices. It also tests the separation filter on moduli where the unfiltered list has genuine repeated reductions. It complements the uniform proof above.
