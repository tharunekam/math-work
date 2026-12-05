# Many inverse-base powers with a large identity fiber in prime half-degrees

Let p≥7 be an odd prime, Q=2ᵖ and M=Q+1. Normalize a power permutation of GF(Q²) by prescribing d≡−1 modulo Q−1 and prescribing the unit r=d modulo M. The two normalized members of a Frobenius orbit have slopes r and −r. Write its signed height for the least max(a,b) over positive coprime integers with a≡±rb modulo M.

There are at least √Q/200 distinct **nonfixed reciprocal pairs** of these Frobenius orbits for which the signed height exceeds Q^(1/3)/8 and the differential at increment one has **at least 6p+4 inputs at output one**. Both slopes in each pair have the same height and identity-fiber size. This is a quantitative exclusion for arbitrary high exponents in degrees 2p. W23’s related [high-height exclusion in degrees 4p](https://github.com/tharunekam/math-work/blob/42ffba824ab222d69075213e8075fc2541c52a96/research/math-fleet/workers/w23/runs/20261204-a401119/inverse-index/HIGH-HEIGHT-COUNT.md) has a different degree family, construction and height bound. The present family leaves the classification of all inverse-base slopes open.

## From a torus pair to 6p+4 inputs

Work in the norm-one circle of GF(Q²), of order M. For u≠1 in that circle put x=1/(1+u). Then xᴽ=x+1 and (x+1)/x=u. Write h=u+u⁻¹=1/N(x). For F(x)=xᵈ the real trace-one output is g=F(x)+F(x+1). It satisfies

    g² = (uʳ+u⁻ʳ)/hˢ,      s=d mod (Q−1).

Indeed the two summands are conjugates of product N(x)ˢ=h⁻ˢ, with quotient uʳ. For s=−1 the output equals one whenever v=uʳ and

    (u+u⁻¹)(v+v⁻¹)=1.                                      (1)

Suppose u does not belong to GF(4). Then x lies outside GF(4), and xᴽ=x+1 excludes the proper subfield GF(Q). Thus x has degree 2p. Its entire Frobenius orbit consists of identity-fiber inputs. Translation t↦t+1 preserves this orbit, since on it translation acts as the p-th power of binary Frobenius. Inversion t↦1/t also preserves the identity-fiber equation away from 0,1 by dividing tᵈ+(1+t)ᵈ=1 by tᵈ.

These two Möbius transformations generate PGL₂(GF(2)), of order six and isomorphic to S₃. No nonidentity transformation in this group fixes an element of degree greater than two. The stabilizer of our Frobenius orbit consequently acts faithfully on it and commutes with its cyclic permutation by Frobenius. It embeds in the cyclic centralizer of that full 2p-cycle. The stabilizer contains the translation transposition and the only cyclic subgroup of S₃ containing it has order two. The Möbius transforms therefore give three disjoint orbits of length 2p. All four inputs in GF(4) also give output one, since d is a unit modulo 3. This gives 6p+4 inputs. For a reciprocal exponent, the bijection x↦xᵈ sends identity-fiber inputs to identity-fiber inputs of its compositional inverse.

## Counting primitive pairs in the index-three subgroup

Put L=(Q+1)/3. For primes p≥5, M has exactly one factor of 3, by the residue of 2ᵖ modulo 9. Every prime ℓ dividing L has ord_ℓ(2)=2p. Indeed the order divides 2p, does not divide p, and order two would give ℓ=3. Hence ℓ≡1 modulo 2p.

The smooth projective curve C of (1) over an algebraic closure has genus one. Its equation in the product of two projective lines is (u+1)²(v+1)²=uv. On the torus the partial derivatives are v and u. At u=0 there is one point (0,1), with u vanishing to order two; at u=∞ its unique pole is (∞,1), of order two. The two corresponding boundary points for v are (1,0) and (1,∞). The same local equation after inversion proves smoothness at each boundary point. The curve is geometrically integral: putting t=1/(v+1) yields t²+t=u+1/u, whose two simple poles prevent it from being an Artin–Schreier difference in the rational function field. The smooth bidegree-(2,2) genus formula gives genus one.

Adjoin x³=u and y³=v on C. The four distinct boundary points show that u and v are independent modulo cubes in the geometric function field: at the zero of u the valuation of uⁱvʲ is 2i, and at the zero of v it is 2j. Thus the Kummer cover is connected and geometrically integral of degree nine. Equivalently, adjoining the first cube root is an irreducible cubic extension; at the zero of v this first cover is unramified, and v still has order two and cannot be a cube in that extension. Each of the four boundary points has three lifts with ramification index three, since the other coordinate is a unit there and the residue field is algebraically closed. All ramification is tame and there is no ramification on the torus. Riemann–Hurwitz gives 2g−2=4·3·(3−1)=24, so the normalized cover has genus 13. [Kummer extensions](https://www.bdim.eu/item?fmt=pdf&id=tesi_2019_BoniniMatteo_1#page=25) and [the Riemann–Hurwitz formula](https://stacks.math.columbia.edu/download/curves.pdf#page=24).

To count circle-valued x,y, choose ω in GF(4) with ω²+ω+1=0. The coordinate x=(t+ω)/(t+ω²) identifies the projective t-line over GF(Q) with the norm-one circle on rational points, since p is odd. Make the same substitution for y. Frobenius on the two constants sends x,y to their reciprocals, and the equation is invariant under those inversions. The substituted curve and its smooth normalization are therefore defined over GF(Q). None of the boundary points of the normalization are rational: their image on at least one t-line is ω or ω². On the torus the cover is étale. The Hasse–Weil bound gives at least Q+1−26√Q rational points. Cubing on the rational circle is nine-to-one on ordered pairs in the index-three subgroup. Thus at least (Q+1−26√Q)/9 ordered pairs (u,v) in that subgroup satisfy (1). [Hasse–Weil bound](https://www.mathe2.uni-bayreuth.de/stoll/teaching/ArithHypKurven-SS2019/Skript-ArithHypCurves-pub-screen.pdf#page=15).

Each coordinate u permits at most two v, and conversely. Deleting pairs in which either coordinate fails to generate the order-L subgroup deletes at most 4(L−φ(L)) pairs. The remaining count is at least

    A = (Q+1−26√Q)/9 − 4(L−φ(L)).                           (2)

A surviving pair gives a unique unit r₀ modulo L with v=uʳ⁰. Lift it uniquely to r modulo M with r≡1 modulo 3. This is a unit, and still v=uʳ. The Chinese remainder theorem with −1 modulo Q−1 supplies a unit exponent d. Since the order of u is L>3, the identity-fiber bound applies.

## Bounding the number of points on each slope and removing small heights

For any r₀ modulo L there are integers a,b, not both zero, with |a|,|b|≤⌈√L⌉ and a+r₀b≡0 modulo L. Apply pigeonhole to i+r₀j with 0≤i,j≤⌈√L⌉. Every pair of slope r₀ lies on uᵃvᵇ=1. On C this is a nonconstant character because the four boundary divisors are disjoint. Its pole divisor has degree 2(|a|+|b|), so its fiber of value one contains at most 4⌈√L⌉ geometric points. In particular this bound includes inseparable characters.

Let H=⌊Q^(1/3)/8⌋. There are at most 2H² candidate full slopes of signed height ≤H: the denominator of a reduced fraction representing a unit modulo M is coprime to M. Each such slope accounts for at most 4H incidences, using its own bounded relation on the same elliptic curve. After removing all such slopes we therefore have at least

    (A−8H³)/(4⌈√L⌉)                                          (3)

distinct normalized oriented slopes having the required height and identity-fiber bound.

The only Frobenius rotations preserving the normalized residue modulo Q−1 are powers of 2 with shift 0 or p modulo 2p. These preserve r or change its sign. Requiring r≡1 modulo 3 selects exactly one orientation. Reciprocation preserves this convention and swaps u,v in (1). A fixed reciprocal orbit thus satisfies r²≡1 modulo L. There are at most 2^ν such slopes, where ν counts the distinct prime factors of L. Removing them and dividing by two gives distinct nonfixed reciprocal pairs.

## Effective constants

For p≥31 every prime factor of L is at least 2p+1>32, so ν≤p/5. The j-th smallest such prime is at least 2pj+1. Consequently

    (L−φ(L))/L ≤ Σ_(ℓ|L, prime) 1/ℓ ≤ (1+log(p/5))/(2p) < 1/20.

The last expression decreases for p≥31 and log(31/5)<2. Equation (2) now gives A≥2(Q+1)/45−26√Q/9. Since 8H³≤Q/64 and 2/45−1/64−1/36=1/960, we have A−8H³≥Q/36 for p≥31. Also 4⌈√L⌉≤(7/3)√Q for Q≥2³¹, by squaring after replacing the ceiling by √L+1. Thus (3) is at least √Q/84. Finally 2^ν≤Q^(1/5)≤√Q/600 for p≥31, since 2^(93/10)>600. Half of √Q(1/84−1/600) exceeds √Q/200.

For p=13,17,19,23,29 the integer-only evaluation of (2) and (3), including the fixed reciprocal subtraction, gives respectively **1, 7, 14, 59 and 365** distinct pairs. Each count exceeds √Q/200. For p=11 direct enumeration finds six eligible nonfixed reciprocal pairs; one explicit exponent is d=4,044,871 with 70 independently evaluated inputs at output one. The same direct computation at p=13 finds eighteen pairs. At p=7 use the full order-129 circle in the finite enumeration. The signed orbit r=49 and its reciprocal give one eligible pair; d=13,207 has 46 verified identity inputs. The threshold on p for this conclusion is sharp among odd primes: at p=3 and p=5 every normalized inverse-base permutation has exactly four identity inputs, by a direct full-field census. [Boundary census](boundary.py) and [results](boundary.txt). [Finite bound verifier](bounds.py), [results](bounds.txt), [finite-field verifier](small.py) and [direct results](small.txt).
