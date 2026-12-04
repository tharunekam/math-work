# Root numbers of the four coefficient-six elliptic curves

Over the degree-15 pair field K the global root numbers are

| Root class | 0 | 3 | 40 | 43 (overlap) |
|---|---:|---:|---:|---:|
| Root number | +1 | +1 | −1 | −1 |

These signs are unconditional. Algebraic rank parity for these curves requires a separate theorem or hypothesis. In particular the odd sign on the overlap curve, whose known Mordell–Weil rank is at least two, suggests looking for a third point.

## The dyadic isogeny

The only place on E43 requiring a wild potentially good calculation lies above 2, with ramification index 12 and residue field of order 2. Use the small integral model in roots.gp, identifying it with the pointed E43 by its invariant ratios and a field square test. Write b2,b4,b6 for its standard Weierstrass quantities. Scaling the completed-square equation by X=4x gives the monic two-division cubic

    f(X) = X³ + b2 X² + 8 b4 X + 16 b6.

The displayed integral-basis seed a satisfies v(f(a)) > 2v(f′(a)). It determines an actual local root r, with v(r−a) ≥ 522. After shifting by r the two isogenous models are

    W : Y² = X³ + A X² + B X
    W′: Y² = X³ − 2A X² + C X,

where A=b2+3r, B=f′(r), C=A²−4B. Their valuations are 22, 20 and 84. The sign formula for this rational 2-isogeny is

    w = (−1)^ord₂(#coker φ / #ker φ) · (A,−B) · (−2A,C).

Both local Hilbert symbols equal +1. Replay replaces the three coefficients by the seed values, with error of valuation at least 522. It shortens each Hilbert argument by explicit squares and a relative perturbation of valuation greater than 2v(2). Hilbert reciprocity then computes the difficult dyadic symbol from the real embeddings, odd primes dividing the arguments and the other dyadic place of ramification degree three. All terms are exact. [Dokchitser and Dokchitser, equation in Conjecture 5.3 and Theorem 5.7](https://arxiv.org/pdf/0906.1815)

The standard quotient isogeny preserves the displayed differentials dX/(2Y). Consequently #coker/#ker is the target-to-source ratio of the respective Haar volumes. On the two curves with the seed coefficients the minimalizing scale valuations are 14 and 23. Both reductions are additive, with Tamagawa number 1, so the volume ratio has 2-adic valuation 23−14=9. In detail, on an integral model a change X=u²X′+r sends its displayed differential to u⁻¹ω′. Its volume is the minimal volume times q^v(u), where q=2. For a minimal model the volume equals the Tamagawa number times the number of smooth special-fiber points divided by q. Both additive smooth groups have q points. This gives wild local root number −1.

## Precision for the Haar volumes

Here is an explicit stability bound for the computation on the seed coefficients. Suppose an integral equation is Y²=g(X), with g a monic separable cubic over a local field. Write d=v(disc(g)), e=v(2), k=d+e and q for the residue field size. The volume of the integral affine part for dX/(2Y) is determined by the coefficients modulo π^(2k+1).

Indeed there is an integral Bézout identity for g,g′ with right side the cubic discriminant up to sign; it is obtained from the adjugate of their Sylvester matrix. At any X at least one of g(X),g′(X) therefore has valuation ≤d. At a solution of Y²−g(X)≡0 modulo π^(2k+1), the two gradient entries 2Y,g′(X) cannot both have valuation greater than k. Otherwise v(Y)>d and v(g(X))≤d, contradicting the congruence. Partition into two-coordinate disks modulo π^(k+1). In each disk meeting the congruence, choose a gradient entry of smallest valuation l≤k. For a fixed value of the other coordinate, the polynomial in that coordinate maps its disk bijectively onto a disk modulo π^(k+1+l). This follows by dividing the expansion by π^(k+1+l); the resulting linear coefficient is a unit and all higher coefficients lie in the maximal ideal. Hensel lifting gives the claimed bijection and scales Haar measure by q^−l.

It follows that, for n≥2k+1, q^−n times the number of affine solutions modulo π^n equals the volume of the integral affine part. The omitted formal neighborhood of infinity has parameter −X/Y in πO and volume q^−1 for every integral Weierstrass equation. The complete local volume is consequently determined by the same bound. Congruent coefficients at that depth also have the same discriminant valuation.

Here d=124 and 236 for W and W′ respectively, using disc(g)=B²C and disc(g′curve)=C²·16B. The common sufficient exponent is 497. The root precision exceeds this bound, preserving both volumes under the substitution r→a. This justifies using the exact number-field calls to Tate's algorithm on the two seed models for the actual local isogeny.

## Other places and twists

The code computes the conductor and Tate data of E43 and enumerates every bad place. For multiplicative reduction the sign is −a_v. At the additive potentially multiplicative places of residue characteristic three it uses (−1,−c6). At type III over five it uses the residue symbol of −2, and at type I0* over seven the residue symbol of −1. All good places give +1. Each of the nine infinite places contributes −1. The products above the rational primes 2,3,5,7,71,2141 are respectively −1,−1,+1,+1,+1,+1. [Conrad, Conrad and Helfgott, Theorem 3.1](https://math.stanford.edu/~conrad/papers/rootnumberfinal.pdf)

The unramified-twist packet proves that E0 and E3 are quadratic twists by a character split at all bad places and unramified elsewhere, and likewise for E40 and E43. Thus each pair has identical root numbers. Between E0 and E43 the characters split at every bad rational prime other than seven. At odd places outside the listed support the twisting elements are units and twisting a good curve by an unramified character preserves good reduction. The separate Tate calculation on E0 at all nine places above seven gives product −1. This changes the E43 global sign to +1.

## Replay

Use PARI/GP 2.17.2. From this directory run

    sha256sum -c MANIFEST.sha256
    gp -fq -s 512M ../../next-ratio/fields.gp ../pair.gp roots.gp > /tmp/c6-roots.txt
    cmp /tmp/c6-roots.txt receipt.txt

Require an empty stderr as well as matching stdout. The elliptic rank and the existence of points in the missing 2-Selmer class remain open.
