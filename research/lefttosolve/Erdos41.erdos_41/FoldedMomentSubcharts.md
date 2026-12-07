# Exact folding of higher moment curves into lower moment charts

Let E=F_m⊂K=F_(m^d) be a finite extension of degree d and let α∈K* generate it. For an integer h≥1 define

    T(u)=u+αu²+⋯+α^(d−1)u^d,  u∈E.

If p=char E>hd, the h-moment chart over K contains a size-m B_(hd) subchart, namely Γ_h(T(E)). More precisely there is an explicit E-linear isomorphism E^(hd)→K^h taking each full Γ_(hd)(u) to Γ_h(T(u)). It preserves every integral additive relation in both directions, at every order. In particular the subchart has size |K|^(1/d), achieving the extremal exponent for B_(hd) sets in the ambient group of size |K|^h: the general multiset count is binom(n+hd−1,hd)≤|K|^h. For the cubic chart over a quadratic extension, even the much stronger order-six property holds on |K|^(1/2) vertices. This also gives size |K|^(1/2) B₄ and B₅ subsets there.

## The linear change of ambient coordinates

Expand T(U)^j=Σ_b C_(j,b)U^b. Every term contributing to degree b uses exactly the factor α^(b−j). Its other coefficient is the number of j-tuples of input degrees in {1,…,d} with sum b. For b=jd−v and 0≤v<d this number is binom(j+v−1,v), by assigning the total deficit v among the j maximal degrees. In particular the d consecutive top coefficients of T(U)^j are

    binom(j+v−1,v) α^((d−1)j−v),   0≤v≤d−1.

They are E-linearly independent: the binomial scalars are nonzero, and d consecutive powers of a nonzero degree-d generator are a basis (even if the lowest of the exponents is zero). Define the coordinate map on arbitrary y∈E^(hd) by j-th output Σ_b C_(j,b)y_b. Its j-th row sees no b>jd. Once y₁,…,y_((j−1)d) are known, the displayed basis recovers exactly the next d entries from its K-valued j-th output. This proves the isomorphism and the asserted identification of curve points. In particular T is injective, since the first row alone recovers the first d moments. Newton identities in p>hd give the B_(hd) property including all repeated summands.

For instance d=2 gives T(u)=u+αu². At each j the two new coefficients are jα^(j−1) and α^j. For h=3 this identifies the usual six-coordinate moment row with a six-dimensional linear image of (T,T²,T³) over the quadratic field.

## Exact characteristic requirement for linear equivalence

For h,d≥2 the displayed linear coordinate map is invertible precisely when h+d≤p+1. Its block triangular diagonal consists exactly of the preceding binomials, up to nonzero basis factors. If h+d−2<p all are nonzero. If h+d−2≥p choose 1≤a≤h−1 and 1≤b≤d−1 with a+b=p and a,b<p; then binom(p,b)=0 mod p. This last choice also works when either bound exceeds p−1 by taking the other positive summand first. For h=1 or d=1 no such restriction is needed. Thus one may have linear equivalence even when hd≥p. In every invertible case Γ_h(T(E)) is at least B_min(hd,p−1); when hd≥p−1 this is exact because p copies of either of two different points have the same zero sum in characteristic p.

Tower folding composes: for a tower of finite extensions with degrees d₁,…,d_r, apply the folding map starting at the outermost h and then at h d_r in the next field, and so on. Under the relevant nonvanishing conditions a fully nested subchart of the outer Γ_h is linearly equivalent over the smallest field to its order h∏d_i moment curve. The resulting hierarchy trades a fixed factor of field dimension for the same factor in authenticated moment order. It does not give compatible cubic-density embeddings into the ordinary integers.
