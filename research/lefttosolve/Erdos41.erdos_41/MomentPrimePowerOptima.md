# Exact affine digit optimum in every prime-power field degree and every additive order

Fix h≥2 and an extension degree e which is a power of a prime (also allow e=1). The field characteristic p tends to infinity independently of this integer degree. Define

    a=e/h,
    φ_j(s)=min_{d|e} d (j ceil(s/d)−j+1),
    D(s)=Σ_{j=2}^{h−1} φ_j(s),
    Γ(h,e)=min_{1≤s≤e} max(a,s−1) / (e+D(s)+max(a,s−1)).

In the affine moment graft architecture of MomentJetSubspaceBarrier.md, the optimal lower logarithmic exponent is exactly Γ(h,e). One construction attains the uniform lower bound A(X)≫X^{Γ(h,e)} and a positive critical upper density. Here the high coordinates are all components of (x,x²,…,x^{h−1}), the low radix and the previous height are comparable to p^e, and the new height is comparable to p^{he}. The upper bound holds also for general fixed e not a prime power.

For example at order three every odd prime degree e≥5 yields exactly 1/6 for e≡2 modulo three, and e/(6e+1) for e≡1 modulo three. Degree three itself gives 1/7 and degree two 2/11. At higher orders the tower construction improves on the quadratic digit ordering: h=5,e=4 gives 1/11, h=6,e=4 gives 1/13, h=7,e=4 gives 4/67, h=9,e=8 gives 1/23. These exponents concern the simultaneous critical-peak property.

## Jet and product bound

For any nonzero s-dimensional F_p subspace T⊂K=F_{p^e}, let T^j denote the span of j-fold products. Its dimension is at least φ_j(s). To see this let H be the stabilizer field of T^j, d=[H:F_p], and W=HT the H-linear span. Then W^j=T^j and dim_H W≥ceil(s/d). The stabilizer in K of any W^k for 1≤k≤j is contained in the stabilizer of W^j: multiply the inclusion by W^{j−k}. Since every W^k is H-stable, all these stabilizers equal H. Iterating the linear Kneser inequality over H yields dim_H W^j ≥ j dim_H W−j+1. This proves the bound. The minimum formula is always ≤e by the choice d=e.

The smooth-jet and point-counting theorem in [MomentJetSubspaceBarrier.md](MomentJetSubspaceBarrier.md) now excludes a rational stratum of dimension s or larger in any affine high-moment plane of dimension s+D(s)−1. The functions φ_j are nondecreasing and the first moment itself requires s tangent dimensions. Each such plane therefore contains O_{h,e}(p^{s−1}) graph points. Fix t=s+D(s)−1, put m=max(a,s−1) and X=floor(p^{e+D(s)+m}). The number of t-free-digit planes met by a height-X interval is O_{h,e}(p^{m−s+1}), so its new count is O_{h,e}(p^m). The previous seed contributes at most O_{h,e}(p^a) by h-term counting. This height is below the next full endpoint, since D(s)≤(h−2)e and m<e. Taking each s yields the displayed upper bound.

## A single simultaneous product-minimizing flag

Suppose e is a prime power. There exists a nested flag 0=T₀⊂T₁⊂⋯⊂T_e=K with dim T_s=s and dim(T_s^j)=φ_j(s) for every s≥1 and j≥1. The assertion for e=1 is immediate. Write e=ℓf with ℓ the prime dividing e, take the unique subfield H of degree f, fix a polynomial basis 1,η,…,η^{ℓ−1} over H, and use inductively the flag inside H. For s=uf+r, 1≤r≤f, put

    T_s= H + Hη + ⋯ + Hη^{u−1} + T'_r η^u,

with the first sum empty for u=0. In the product space T_s^j, every coefficient exponent below ju is fully spanned over H: choose powers from the allowed first u+1 slots summing to that exponent, with at least one factor in a lower, unrestricted H slot; the other coefficients can all be fixed nonzero. The last formal coefficient is precisely (T'_r)^j. If ju≥ℓ, the full lower slots already span K. If ju<ℓ there is no reduction of these powers and the dimension is ju f+φ_{j,f}(r). Thus in both cases the result is min(e,ju f+φ_{j,f}(r)). Every proper divisor of e divides f, hence this is exactly φ_{j,e}(s) by its divisor formula. This proves simultaneous optimality of the flag, not merely separate minimum dimensions for each moment.

## Encoding this flag

Choose a prime-field basis adapted to T_s, so parameter digits 1,…,s span precisely T_s. For each 2≤j<h independently choose a coordinate basis adapted to the nested product spaces T_s^j. In the high integer, for s=1,…,e in order, first add all not-yet-allocated j-moment coordinate digits needed for T_s^j, over all j=2,…,h−1, then add the s-th parameter digit. Every such coordinate is ultimately allocated. Encode in radix b=hp. Low digits encode all prime-field components of the last moment a^h; use a fresh-count marker with a low radix comparable to p^e, above the old maximum. The mixed comparison and Newton proof are those of [SubfieldMomentGrowth.md](SubfieldMomentGrowth.md). A parameter whose coordinates above s vanish contributes zero to later nonlinear digits by the defining flag property.

Order T_s/T_{s−1} by its distinguished s-th coefficient. For each 1≤k≤p all p^{s−1}k parameters in its first k layers are present by

    C_{h,e} p^{e+D(s)+s−1} k.

This follows from the position of the s-th parameter digit and the fact that all less significant high digits are bounded by the radix. The endpoint has p^e new points at height comparable to p^{he}; a nonzero top parameter digit gives the matching lower height. Choose successive p comparable to R^{1/e}. After one stage the old cardinality is comparable to p^a.

At stage s the completed T_{s−1} supplies p^{s−1} points, in addition to the old p^a already available. Stages s≤a can simply be skipped for lower-growth purposes: their whole completion heights are at most a fixed constant times p^{e+D(s₀)+a}, where s₀ is the first integer strictly greater than a. The old count pays X^{Γ} up to this latter height by the s₀ inequality in the definition of Γ. For s≥s₀ put m=max(a,s−1). Through height C p^{e+D(s)+m} the previous completed level and old seed pay X^{Γ}, using also the preceding level estimate before its completion. Above this crossover, the displayed layer bound supplies ≫min(p^s,X/p^{e+D(s)}) sites through completion at C p^{e+D(s)+s}; the exponent Γ is paid because X^{1−Γ}≥c p^{e+D(s)} there. Inducting over the finitely many levels covers all intermediate heights. Rounding k and fixed constant factors only change the implied constant. This proves the claimed exact optimum.

At prime e, φ₂(s)=min(e,2s−1). For h=3 the worst s lies among floor(e/3)+1 and ceil(e/3)+1, with the trivial adjustment at small degrees. Checking these entries gives the prime-degree values stated above. The field-degree barrier of 2/11 at h=3 remains uniform over all fixed degrees, with equality at every even degree.
