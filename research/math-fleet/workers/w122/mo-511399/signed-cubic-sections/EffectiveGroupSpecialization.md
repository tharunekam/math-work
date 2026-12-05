# Effective integral specialization of a rational section on the Sadowski conic

Let m=(s−2)/(t+1)=u/v, with u,v coprime, v>0 and s²=33t²+46t+17 for positive s,t. Write G=m²−33 and δ=u²−33v². The norm identities in FiveMarkConic.md give δ ∣ 32, δ<0 and 0<√33−m<7/v².

The following algorithm extracts a numerical upper bound on v for the integral specializations of any rational function x(m) outside the explicitly described constant-remainder case. It needs only univariate polynomial arithmetic over the rationals and sign calculations at a quadratic number. In particular it turns the previously known finiteness result for each nonregular rational section into an effective finite search.

## Removing the poles above infinity

Write x=n/d in lowest terms with integral polynomial coefficients, h=ord_G(d) and d=Gʰb. If h>0, invert b modulo Gʰ and let P be the remainder of n/b modulo Gʰ, with rational coefficients and degree less than 2h. If h=0 set P=0. The rational function x−P/Gʰ is regular at both roots of G.

Let L be 32ʰ times a positive common denominator of P. At any allowed parameter, LP/Gʰ is an integer: every monomial mⁱ/Gʰ equals uⁱv^(2h−i)/δʰ, where 0≤i<2h. Thus if x is integral, so is R=L(x−P/Gʰ).

Suppose R is nonconstant. It is continuous at √33, with real quadratic value α. If α lies between consecutive integers, isolate both bounding integers from R by a polynomial sign calculation around √33. If α itself is an integer, R−α is nonzero on a sufficiently short punctured interval to its left: remove its exact factor Gᵃ and test the remaining polynomial. The two adjacent integers are also separated there. In either case there is an explicitly computed open left interval ending at √33 on which R is not integral. Once v is sufficiently large, 0<√33−m<7/v² places m in this interval. Factorization or exact substitution at every remaining Pell parameter finishes the search, including points at which the section is the point at infinity.

If R is constant, x is regular away from the two poles above infinity. Integral specializations in this case can also be described effectively. For each allowed integer δ, homogenize P as above and clear its fixed scalar denominator and the constant remainder. The condition becomes a congruence on u,v modulo a fixed positive integer depending on δ. Multiplication by a norm-one Pell unit acts invertibly modulo this modulus. Enumerating its finite orbit on each seed identifies all integral specializations. For the generic sections below the constant-remainder positive input functions are identified directly with the five published marks.

## Application to the rank-three section group

Use the signed points S,R,L with abscissas 0, 4t+1 and (21t+13+3s)/2, and the ordinates in five-conic-family.json. The SadowskiSections.md calculation identifies these three directions, together with the four rational two-torsion points, as generators of the generic rational group. Reversing the sign convention for any generator preserves the coefficient ball. For each word iS+jR+kL+T identify opposite points, include every torsion T, and use the original x-coordinate of the elliptic curve.

For |i|+|j|+|k|≤5 this gives 464 choices. They consist of the identity, nine known abscissas (the six ordinary marks and three two-torsion abscissas), and 454 others. The effective test rules out any positive integral specialization of each of those 454 sections at every positive Pell parameter. The primary implementation checked 1,072 finite parameter/section pairs. Its largest section degree was 78.

The independent reconstruction switches to monic coordinates U=bcx, V=bcy, uses binary scalar multiplication, regroups the sums, and handles a translation by a two-torsion root e with U' = e + (e−e₁)(e−e₂)/(U−e). It verifies the rational identity against the original-coordinate calculation. It removes the principal part one Laurent coefficient at a time, determines the neighboring integers at a rational sample, and uses Bernstein sign bounds to certify the entire limiting interval. The independent bounds leave 1,051 finite specializations at radius five; none of the 454 other sections has a positive integral specialization. The complete search in a coefficient ball puts no upper bound on the Pell parameter or on the abscissa. A larger generic word or a point particular to a specialized fiber can still produce a new input.

    python pell_group_sections.py 5
    python verify_group_sections.py 5

## Radius ten

For |i|+|j|+|k|≤10 there are 3,124 words up to sign and including torsion translates. Ten give the identity or one of the known coordinates. All 3,114 remaining sections have no positive integral specialization at any positive Pell parameter. The original-coordinate algorithm checked 8,378 finite parameter and section pairs. The independent monic-coordinate algorithm checked 8,164 using independently computed interval bounds. The maximum abscissa degree was 304 in both methods. The independent report splits the enumeration by the first coefficient from 0 to 10. Each shard has the exact number of words dictated by the coefficient ball.

    python pell_group_sections.py 10
    for i in $(seq 0 10); do python verify_group_sections.py 10 "$i"; done
