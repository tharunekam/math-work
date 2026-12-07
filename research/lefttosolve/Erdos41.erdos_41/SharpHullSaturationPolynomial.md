# Sharp two-endpoint saturation for normalized finite B_h rows

Let F={0=a₀<a₁<⋯<a_{m−1}=M} be B_h, with m≥2. Let H_h(m) be the maximum possible count, in the closed hull [0,M], of old sites and of fresh sites whose insertion breaks B_h. The maximum has an exact formula, and a single configuration attains every contribution to it simultaneously.

For u∈ℤ^(m−2), let P(u) and Q(u) be the sums of its positive and negative parts. For k=1,…,h use all u with P≤h and Q≤h−k. Write

    a=k+Q−h,        b=h−P,
    R(k,u)={r mod k : a≤r≤b, gcd(k,u₁,…,u_{m−2},r)=1}.

**Theorem.**

    H_h(m)=1+Σ_{k=1}^h Σ_u |R(k,u)|.

If h=3 and d=m−2, the integer-valued polynomial is

    H₃(m)=5+17 C(d,1)+36 C(d,2)+43 C(d,3)+30 C(d,4)+10 C(d,5).

At m=2,3,4,5,6,7 this gives 5,22,75,207,491,1040. All counts include both endpoints and all interior old sites. The one-sided polynomial for [0,∞) is recorded [separately](SharpNormalizedSaturationPolynomial.md).

## Counting translation classes

An obstruction form is c/k with gcd(c)=1, k=Σc>0 and Σcᵢ⁺≤h. It yields an excluded point whenever the value is integral and in the hull. Every excluded site comes from such a form, including the old sites via projections. Fix k and the m−2 internal numerator coefficients u. Let r be the coefficient at M. The coefficient at zero is k−P+Q−r. The positive mass condition is

    P+max(r,0)+max(k−P+Q−r,0)≤h.

It is equivalent to P≤h, Q≤h−k and k+Q−h≤r≤h−P. Primitivity is precisely the gcd condition in R.

Changing r by k increases the value by M, since the coefficient at zero decreases by the same k. Members of one class indexed by k,u and r mod k therefore give at most one value strictly between 0 and M. The projection class k=1,u=0 contains both endpoints and supplies no strictly interior value. Every count in [0,M] is thus at most the displayed formula, even if different forms accidentally give equal values or nonintegers.

## Why centering all internal sites attains the upper bound

Write tᵢ=aᵢ/M and z=Σuᵢtᵢ. A representative gives an interior value exactly when r belongs to the open interval (−z,k−z). At tᵢ=1/2 its center is (k−P+Q)/2, precisely the center of the entire permitted interval [a,b]. A sufficiently small generic perturbation around 1/2 works for all the finitely many k,u at once.

If b−a<k, the width-k open target contains every permitted integer with positive margin at its two extremes. If b−a>k, the target closure lies strictly within the permitted interval, and its width k captures a representative of every residue as long as its endpoints are not integers. If b−a=k, at exact centering [a,b] is the target closure. A small nonzero perturbation includes exactly one of the two old bounds and all integers strictly between them, capturing every residue. Primitivity depends only on the residue. For nonzero u choose the perturbation so that z is never integral. For u=0 the hit forms are precisely the reduced fractions in [0,1] of order at most h, with 0 and 1 in the same translation class.

Choose these internal coordinates rational, increasing, and off the finitely many hyperplanes producing accidental equality of distinct affine forms. Different forms have different affine coefficient data on the internal coordinates and constant term, unless they are identical. Hence every interior class has a separate output, and the old row itself is B_h by excluding the finitely many nontrivial h-sum hyperplanes. Scale all coordinates by common denominators and by lcm(1,…,h) to make all the required outputs integral.

One explicit choice used by the executable has D=lcm(1,…,h), B=8Dh+3, T=D B^(m+2), M=2T, and aᵢ=T+D B^(i−1) on the internal sites. Coefficient digits and their differences have magnitude <B, while any nonzero leading difference in the coefficient of T is at least 1/D and dominates all digit differences. In a possible h-sum equality the leading difference must vanish, then digit equality forces matching internal multiplicities, then the leading equality forces matching multiplicity at M. The zero multiplicities agree by the lengths. The same two-step argument separates all distinct primitive forms. For every nonzero u the small digit perturbation is nonzero, so z avoids integers. At m=2 there are no internal sites and the formula simply counts reduced fractions in the closed interval.

## Polynomial and top coefficients

For fixed h, collect the contributions by the number j of nonzero internal coefficients. Let b(h,j) be the above sum over u∈(ℤ\{0})^j and k. Then

    H_h(m)=1+Σ_{j=0}^{2h−1} b(h,j) C(m−2,j).

The coefficients are independent of m, and can be obtained without enumerating rows. For h=1,2,3,4 the coefficient lists starting at j=0 are respectively

    (1,1)
    (2,5,6,3)
    (4,17,36,43,30,10)
    (6,36,114,228,304,265,140,35).

For h≥2 put J=2h−1. On J nonzero internal sites only k=1, P=h, Q=h−1, all coefficients of magnitude one, can occur. This gives b(h,J)=C(J,h). For j=J−1 and k=1 the vectors use either all unit coefficients or one doubled coefficient. The all-unit vectors have h−1 or h positive entries. The doubled vectors have h−1 positive entries with one doubled positive, or h positive entries and one doubled negative. At k=2 only the unit vectors with h positive entries occur, with one endpoint residue each. Combining yields

    b(h,J−1)=h C(J−1,h−1)+h C(J−1,h)=h C(J,h).

Thus, for fixed h≥2, the two highest terms in H_h(m) are

    (m^(2h−1)−(2h−1)m^(2h−2))/(h!(h−1)!).

The exact class count supplies a finite no-hole consequence. If a B_h row has no admissible fresh site anywhere between its extrema, then its diameter is at most H_h(m)−1. Otherwise at least M+1−H_h(m) distinct missing sites in its hull individually preserve B_h upon insertion. They need not be mutually compatible.
