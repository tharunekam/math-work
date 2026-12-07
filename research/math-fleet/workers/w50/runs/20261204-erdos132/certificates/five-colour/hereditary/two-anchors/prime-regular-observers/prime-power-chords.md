# Old spoke distances for all prime-power regular polygons

Let H be the vertices of a regular m-gon normalized to the roots of unity, and let P be any point outside H. Count the sites u∈H at which |P−u| is a positive internal chord length of H.

| Order m | Sharp maximum |
| --- | ---: |
| 2,3,4 | 2 |
| 2ˢ≥8 | 3 |
| 3ˢ≥9 | 4 |
| qˢ for prime q≥5 | 2 |

Each maximum can be attained by a noncentral point off the unit circle. For m=3ˢ≥9 there is an exact classification of all observers attaining at least three hits. They are the points −(u+v) where the vertices u,v belong to distinct cosets of the subgroup of order three. There are exactly m(m−3)/2 such observers, and each has four hits.

## Why every hit has a signed three-vertex representation

Write m=qˢ, ζ for a primitive m-th root and R=ℤ[ζ]. If there are fewer than three hits, the upper bounds hold. With three distinct hit sites, rotate one to 1 and solve the two range differences as in prime-chords.md. This operation shows that P lies in the field of fractions of R, and all denominators are products of nonzero differences of vertices. Put π=1−ζ. Every nonzero difference is a unit in R[1/π]: up to a root-of-unity factor it is 1−η with η of order qᵘ>1, and 1−η divides Φ_{qᵘ}(1)=q by the product over the primitive qᵘ-th roots. Furthermore

    q=Φₘ(1)=∏_{gcd(k,m)=1,0<k<m}(1−ζᵏ)=π^{φ(m)} · unit.

For k invertible modulo m, (1−ζᵏ)/(1−ζ) is a unit, as witnessed by the geometric progression for the inverse exponent of k. This proves that P∈R[1/π] without any restriction on the residue classes of the three sites.

The map ρ:R→Fq sending ζ to 1 is well-defined since Φₘ(1)=q. Its kernel is πR: if f(1)=kq then f−kΦₘ has an integer factor X−1, and the converse follows by evaluation. Complex conjugation preserves R and satisfies ρ(conj r)=ρ(r).

For a hit at u with old length |1−ζᵃ|, put V=(P−u)/(1−ζᵃ). Its denominator is again a unit in R[1/π], so V=F/πᵈ for an F∈R and d≥0. It satisfies V·conj V=1. If d>0 then reducing F·conj F=πᵈ·conj(π)ᵈ modulo π gives ρ(F)²=0, hence π divides F. Cancel π and repeat. This proves V∈R, without any assumption about the ring of integers or any use of a valuation.

## A unit of absolute value one in R

All embeddings ζ↦ζʰ with gcd(h,m)=1 commute with complex conjugation, so all conjugates of V have absolute value one. There is a short direct proof that V=±ζʲ. Set L=m/q. Choose integer coefficients c₀,…,c_{m−1} with V=∑cⱼζʲ. Averaging V·conj V over its φ(m) conjugates gives

    (q−1) = ∑_{b=0}^{L−1} ∑_{0≤i<j<q} (c_{b+iL}−c_{b+jL})².

Indeed the average of ζ^{hd} over unit h modulo m is zero if L does not divide d, one if m divides d, and −1/(q−1) otherwise. Subtract the geometric sum over multiples of q from the complete geometric sum to obtain this formula directly. Every nonconstant block of q integers contributes at least q−1 to the sum of squared differences. To see equality, separate the k entries at the minimum from the q−k larger entries: there are k(q−k)≥q−1 cross pairs. Equality requires all differences to have magnitude at most one, with exactly one entry distinct from the others. This also applies for q=2. Constant blocks vanish as coefficients of ∑_{i<q} ζ^{b+iL}. Hence precisely one nonconstant block remains and V is ± a single root.

This recovers the needed special case of Kronecker’s theorem without an external number-theory assumption. It gives for every hit

    P = u + v − w,        v,w∈H, v≠w.

The minus sign in V merely exchanges the two remaining vertices. Conversely any such representation gives a hit at u, and also at v if it is a distinct site. Since P∉H, w can equal neither positive summand.

## The three combinatorial cases

For odd q, a vanishing integer combination ∑_{j<m} dⱼ ζʲ has coefficients constant on each block b,b+L,…,b+(q−1)L. Indeed Φₘ(X)=1+Xᴸ+⋯+X^{(q−1)L} divides ∑dⱼXʲ and the quotient has degree <L. Compare two representations of P by moving their negative summands to the opposite side. Each side now has exactly three vertices, counted with multiplicity.

For q≥5 a nonzero positive block would require at least q>3 positive summands. Thus the two triples coincide as multisets, and the two original positive summands are the same unordered pair since P∉H. All hits are among those two vertices. The observer P=1+ζ−ζ² has genuine hits at 1 and ζ. To check P≠0 without a geometric shortcut, the equations ζ²=1+ζ and its conjugate multiplied by ζ² would imply 2ζ=0. To check |P|≠1, use ζ²·conj P=ζ²+ζ−1 and (1+ζ−ζ²)(ζ²+ζ−1)=ζ²−(1−ζ²)².

For q=3 two unequal triple sums can agree only if each side is the complete distinct coset of order three in one block. Compare u+v−w=u′+v′−w′ with different noncancelling decompositions. Then u,v,w′ are exactly one three-point coset and u′,v′,w another. Thus P=−(w+w′). Relative to the first fixed presentation there is only one possible different one: w′ is the missing third member of the coset containing u,v and the second positive pair consists of the two other members of the coset containing w. Conversely every pair w,w′ in distinct cosets gives just these two presentations and all four positive sites are hits. None of these P are zero or unit: there are no antipodes for odd m, and |w+w′|=1 would force w/w′ to have order three. Distinct unordered pairs give distinct observers because a nonzero chord midpoint on a real circle determines its pair of endpoints. The number of unordered pairs in distinct blocks is m(m−3)/2. At m=3 there is only one block, so the maximum stays two.

For q=2, the vertices are the positive and negative members of the rationally independent set 1,ζ,…,ζ^{m/2−1}. Each representation of P is a sum of three signed basis elements. No opposite pair cancels since P∉H, so the signed multiset of terms is unique. Any hitting vertex is one of the three terms. At m≥8 the three sites 1,ζ,−ζ² have different underlying basis indices and P=1+ζ−ζ² hits all three. For the square there are only two indices, so at most two sites. The observer 2+i gives two hits. For the segment with vertices 1,−1 choose i√3.

The proof applies to arbitrary orientation, translation, and positive scaling by similarity. The result is recorded as an independently reproducible mathematical derivation. Current stock uniform sources pertain to prime order. A kernel replay of all prime-power statements requires the localization and block-identification arguments above.

The standard total-ramification result available in [Mathlib](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/NumberField/Cyclotomic/Ideal.html) and the usual Kronecker lemma in [algebraic number theory](https://www.math.toronto.edu/~ila/978-0-387-72490-4.pdf) give an alternate proof of the signed-direction step.
