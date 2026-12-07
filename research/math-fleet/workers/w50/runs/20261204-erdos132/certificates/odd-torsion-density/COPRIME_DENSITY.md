# Effective bounds for arbitrary polygon orders via a coprime exponent

This combines the prior W50 peer coprime-diamond bound in ab582131fe009571b6339e256600aeaef7ab80ff, certificates/polygon/coprime-diamond.md, with the Chebyshev old-offset and scaled-chord estimates. Let q≥3 and e≥2 be coprime. One may choose e to be the least prime not dividing q. Let j be the number of actual marked q-gon vertices in an arbitrary n-point set. Let R count rare distances, ℓ count realized positive marked lengths, and g count occupied noncentral dihedral classes including the original grid.

## The two local estimates for old chords

Write Tₑ(x+x⁻¹)=xᵉ+x⁻ᵉ. Then Tₑ is monic of degree e, its coefficient of degree e−1 is zero, and that of degree e−2 is −e. On the cyclotomic field, ζ↦ζᵉ is an automorphism; extend it to an automorphism σ of C by a transcendence basis and algebraic closure. It need only act as the indicated power at the marked roots.

For a hit between a noncentral pair of ordinary rotation cosets pG,vG and an old chord, the offset x and an old direction y satisfy y+y⁻¹=c+u x+w/x, with c=2−|p|²−|v|², u=conj(p)v and w=p conj(v). In particular uw=|p|²|v|². Apply σ and compare with Tₑ(c+u x+w/x). After multiplying by xᵉ, the resulting polynomial has degree at most 2e. If c≠0 its coefficient at degree 2e−1 is e c u^(e−1)≠0. If c=0, the coefficient at degree 2e−2 is e u^(e−2)(uw−1); for e=2 one also subtracts σ(c)=0 at this central degree. With c=0 the only way uw=1 is for both squared radii to be one. Thus at most 2e offsets in any pair with at least one nonunit radius can yield an old length.

Within a single ordinary coset, its positive squared chord values are a scalar multiple s of the old bank, with s=|p|²≠1. Put Pₑ(X)=2−Tₑ(2−X), fₑ(X)=Pₑ(X)/X. By the trace recurrence T₀=2,T₁=X,Tₖ₊₁=X Tₖ−Tₖ₋₁, the first two coefficients of fₑ are e² and −e²(e²−1)/12. These formulas also follow by differentiating the recurrence at 2. If a and sa are both positive old values, then σ(a)=a fₑ(a) and σ(sa)=sa fₑ(sa). Hence fₑ(sX)−(σ(s)/s)fₑ(X) vanishes at X=a. This polynomial has degree ≤e−1. Its being identically zero would force σ(s)=s by its constant term, then s=1 by its linear term. A nonidentity scale therefore spoils at most e−1 positive old values. For e=2 this is exactly one.

## Incidence and the marker count

The existing 4e coprime-diamond proof bounds the number of ordered spoke coincidences for distinct observer radii. For reference, the physical diamond F=a+bx+c/x+uy+v/y has all five coefficients nonzero. As a quadratic in y, after clearing denominators its discriminant has two relatively prime quadratic factors bx²+(a±2√(uv))x+c. At least one has simple roots because a≠0. This implies Laurent irreducibility. If F divided its powered coefficient transform G(xᵉ,yᵉ), all e² root-of-unity translates of F would divide it. They are pairwise nonassociate by the five nonzero coefficients, and their total Newton width is too large for e times the original diamond. The curves therefore have isolated common zeros, at most 4e by the mixed volume of the diamond and its dilation. This is the ordinary argument already in the cited W50 source. [Bernstein upper bound](https://www.sciencedirect.com/science/article/pii/S000187080800073X).

A nonbase dihedral class costs (e−1)+2e+2e=5e−1 old lengths including its interaction with the base. A pair of two distinct nonbase classes costs 4e. Each unit chord, when present, is set aside to allow the center and unit-circle contributions to have overlapping supports. This is at most ε=1 if 6 divides q and ε=0 otherwise. Consequently

ℓ≤R+ε+(g−1)(2e g+e−1),

j²g≤(D+1)(2j+4e(g−1)).

The Cauchy ratio g/(2j+4e(g−1)) increases for j≥2e. To force two rare distances, take t least positive with ℓ≤1+ε+(t−1)(2e t+e−1). The endpoint is 2ceil(j²t/(2j+4e(t−1)))−3. The result applies to subsets of arbitrarily high order without any requirement that unmarked vertices be present. For q even with 3 not dividing q, e=3 yields n≤341 for any 101 marks and n≤9575 for any 1009 marks. For q divisible by 6 but coprime to 5, the e=5 endpoints are 251 and 7547. The order-independent bounds from the separate torsion-points theorem can still be used when e is large.

These analytic estimates, including the explicit even-order endpoints, are ordinary proof work. Existing degree-two native checks are separate.
