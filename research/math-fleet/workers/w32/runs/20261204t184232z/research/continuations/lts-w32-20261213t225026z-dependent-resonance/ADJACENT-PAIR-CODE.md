# Adjacent-pair spectral code: short fixed-sum masks at arbitrarily small original density

RESEARCH ONLY. This theorem resolves another high-evaluation family that escapes the crude degree cap in GROUPED-SLICE.md. In particular its group length is two, not a large fixed central slice. It uses an arithmetic progression of nonreal pole pairs and a finite-difference polynomial rather than Rolle's theorem on real pole intervals. No exact root proof.

## 1. The actual correlated family

Take r>=2 groups, two slots per group, with square side q_j>=3 (arbitrarily varying with r). The effective variable u_j is in C_j={0,...,q_j-1}+i{0,...,q_j-1}; the two original digits are (u_j, (q_j-1)(1+i)-u_j). Thus W has U=product q_j^2 words, rather than U^2 in the original unrestricted product. For any two words, the original pair difference is (d_j,-d_j).

Choose g_k(T)=1+(1+i k)T for k=1,...,2r, Q_k=N(g_k), G=product g_k and w_k=G/g_k. Choose sufficiently large admissible T by the earlier private-prime CRT. Translate by the common Gaussian sum of the word and divide by T. The actual difference is
    i sum_j d_j product_{k notin {2j-1,2j}} g_k(T)
    = i T^(2r-2) F_d(Y), Y=(1+T)/T,
    F_d(Y)=sum_j d_j product_{k notin {2j-1,2j}} (Y+i k).
It is a Gaussian integer; injectivity and arbitrarily small radius/sqrt(P) follow as before. Unit transfer in group j has exact normalized squared distance P/(Q_(2j-1) Q_(2j)), where P=N(G). For the full effective parity masks, with one larger-color point removed when all q_j are odd, every transfer is attained (choose another common coordinate to avoid deletion). The gcd of these labels is one and every selected private split prime has divisibility and nondivisibility witnesses. The original ambient density is about 1/(2U), with U>=9^r, and may decay arbitrarily faster if q_j grows. This is a primitive balanced family with pair-dependent divisors, not merely a modular incidence model.

For fixed finite alphabets, sufficiently large T ensures exact decoding of the normalized norm polynomial in T by the integer root bound. A norm polynomial identity in T is equivalent to that in Y: for real T !=0, divide by T^(4r-4) and substitute Y=1+1/T, a nonconstant rational transformation. The remaining analysis concerns this exact decoder regime.

## 2. New arithmetic-progression code distance

For a fixed nonzero attained norm polynomial, encode its monic factor shapes by conjugate-root allocations. Real roots have fixed multiplicities; a conjugate pair of total factor multiplicity m has an allocation a in [0,m], encoded by a ones followed by m-a zeros. The total binary code length is at most 2r-2. The Hamming distance between two shapes equals k, the common degree of their reduced monic ratio A(Y)/B(Y), after cancelling common roots. This works with repeated roots, not just squarefree factors.

Let S be the union of the active effective supports of any two difference words d,e with the same norm polynomial and distinct monic shapes. Write s=|S|. At anchors Y=-i(2j-1) and -i(2j), the evaluated F_d and F_e are respectively d_j and e_j times a common nonzero polynomial factor. Consequently their cross products at the two anchors agree, including when one digit is zero. At every j in S, the two polynomials are not both zero at either anchor, so the common factor cancelled in their ratio is nonzero at both. Dividing out this common factor and the nonzero leading constants preserves the cross-product equality. This explicitly handles collisions between DIFFERENT supports; it does not assume the norm identifies support.

Set a(X)=A(-i X), b(X)=B(-i X). For every j in S,
    a(2j-1)b(2j)-a(2j)b(2j-1)=0.
The polynomial D(X)=a(X)b(X+1)-a(X+1)b(X) has degree at most 2k-2: both a,b have degree k with the same leading coefficient; subtract b from a, reducing its degree to at most k-1, and the top degree term of the remaining difference cancels. The polynomial D is not identically zero. Otherwise the rational function a/b would be periodic of period one; any finite complex pole would generate infinitely many poles, and a polynomial of positive degree cannot be periodic, so the ratio would be constant, contradicting distinct reduced monic shapes. Thus the s distinct odd integers 2j-1 are distinct roots of a nonzero degree<=2k-2 polynomial. We obtain
    k >= ceil((s+2)/2).
Unlike the earlier real-pole interval argument, there are no intermediate pole or Rolle exceptions. The equally spaced nonreal anchors make the finite-difference polynomial exact.

## 3. Actual good-edge shape cap via Hamming packing

Let sigma=96/109 <8/9 and retain only actual mixed edges whose effective support is >=sigma*r. Within any fixed norm label, the code of attained good-word shapes has minimum Hamming distance >=ceil((sigma*r+2)/2), since the union of any two such supports is at least sigma*r. Pad the code with zeros to length L=2r-2. Its Hamming balls of radius floor((ceil((sigma*r+2)/2)-1)/2) are disjoint; their radius /L tends to p=sigma/8=12/109. For a binomial coefficient, the elementary Bernoulli mode estimate gives binom(L,t)>=2^(L H(t/L))/(L+1), where H is binary entropy. The exact integer inequality
    109^218 > 2^109 * 12^24 * 97^194
proves H(12/109)>1/2. Hence for all sufficiently large r, uniformly over variable q_j and the norm labels, the number of good monic shapes per label is <=2^r. This is a capacity bound for realized shapes, not a count of arbitrary root allocations. The entropy gap is small (~0.000193), so the asymptotic threshold may be large.

## 4. Actual arbitrary-mask palette lower bound, no primitive threshold

For uniformly independent ambient effective words, group activity is independent Bernoulli with mean >=8/9 in each slot. Hoeffding gives
    Pr[support < sigma*r] <= exp(-2*(8/981)^2*r),
since 8/9-96/109=8/981. For actual disjoint masks A,B of sizes a,c, densities delta_A,delta_B, the good-edge count is therefore >= U^2(delta_A delta_B-exp(-2*(8/981)^2*r)). When the error is <=half the density product, at least ac/2 actual mixed pairs are good.

At any label split its good words into <=2^r monic shapes. Each shape is a primitive Gaussian projective line, with scalar multiplicity bounded by r2(N(gcd(d))) as in DIVISOR-AVERAGED-ENERGY.md. For all sufficiently large r the good supports have size>=2, so the previous support-conditioned divisor average bounds the sum of squared ambient pair weights times scalar multiplicity by 2^16 E, where E=product ((2q_j^3+q_j)/3)^2. Cauchy over shapes, words and labels then yields
    K >= a^2 c^2/(2^(r+18) E).
For balanced masks n=delta U,
    K/n >= delta^3/2^18 * product_j q_j^6/(2 E_j)
         >= delta^3/2^18 * (729/722)^r.
This includes arbitrary variable side lengths and arbitrary coupled masks of fixed positive density INSIDE the paired-sum slice. It also excludes mild exponential thinning inside the slice with delta>=exp(-alpha*r) when alpha<min((8/981)^2, log(729/722)/3). Relative to the original unrestricted 2r-slot product the balanced density is delta/U, at most 9^-r even before additional thinning. Thus this is not covered by the earlier full-ambient density theorem or the large-group intrinsic energy estimate. All bounds count actual mixed edges and the complete actual palette.

No conclusion for low/intermediate T not satisfying exact decoder, arbitrary original masks of the same density, nonadjacent varying pole gaps, or the required epsilon/H construction. The exact balanced root remains open. Ordinary proof reviewed by the same worker; Lean arithmetic certificates do not formalize the polynomial factor code or analytic packing argument.
