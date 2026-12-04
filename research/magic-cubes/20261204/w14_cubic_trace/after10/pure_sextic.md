# Classification and construction for every pure rational sextic cube gap

For nonzero rationals r,s, consider U³−L³=s(rt⁶+1) over Q(t). Up to multiplying the gap by a rational-function cube, rescaling t by a nonzero rational, and t↦1/t, the rank-two cases are exactly

| r | s |
|---|---|
| 27 | 1/4 |
| −1 | 1/4 |
| 432 | 2 |
| −11664 | 2 |

No pure sextic has rank three. This is a signature-(6,0) family, distinct from the signature-(3,3) covers. Each curve w³=rt⁶+1 is geometrically a standard Fermat-sextic quotient; this observation also appears in Beauville, *Some surfaces with maximal Picard number*, after Proposition 7, https://doi.org/10.5802/jep.5 . The rational twists and fixed-target rank conditions are essential here.

## All three contributing elliptic quotients

On C:w³=rt⁶+1, dividing U,L by w gives a rational equivariant map to the constant target E_s, in short form Y²=X³−432s² with simultaneous deck action α:(X,Y)↦(ωX,Y). On C put σ:w↦ωw. The curve has genus four, and its holomorphic forms of character ω are dt/w², tdt/w², t²dt/w². The opposite eigenspace has dimension one. The following three rational elliptic quotients each furnish one of the three relevant differential lines.

1. The map (X,Y)=(rw,r²t³) has short coefficient −r³. Pulling back dX/(2Y) gives t²dt/w². 
2. The map (X,Y)=(w/t²,1/t³) has short coefficient −r. Pulling back gives −dt/w².
3. Quotient by t↦−t, using x=t². The genus-one plane cubic w³−rx³=1 is birational to the Fermat curve U³−L³=r via U=w/x,L=1/x. It gives the third short coefficient −432r². The differential dx/w² pulls back to 2t dt/w². In these coordinates the deck map on the genus-one curve can have a translation part; its linear action on the Jacobian has the required character, since the differential transforms by ω.

Their independent differential lines imply surjectivity from Jac(C) onto the product. The residual one-dimensional abelian factor has the opposite deck orientation and cannot contribute an equivariant homomorphism to E_s. Conversely any equivariant Q-homomorphism on the Jacobian gives a rational equivariant curve map upon composing with P↦[3P−D₃], where D₃ is the pullback of a rational base point. Thus ranks can be counted using the homomorphisms irrespective of possible flex translations. Since End_Q(E_s)=Z, each of the three rationally isogenous factors contributes exactly one to the rational rank.

For rational short coefficients c,d≠0, the j=0 curves with those coefficients are Q-isogenous precisely if d/c is in Q^×6 or in −27Q^×6. Necessity holds already over K=Q(ω), because after choosing a sixth root of d/c all geometric homomorphisms are the resulting twisting isomorphism times an Eisenstein endomorphism, and these endomorphisms are all K-defined. A sixth root z∈K of a rational has z/bar z a sixth root of unity. Multiplying by an Eisenstein unit puts z either in Q or in √−3·Q, producing the displayed two possibilities. Sufficiency uses a rational scaling and the explicit 3-isogeny (X,Y)↦((X³+4c)/X²,Y(1−8c/X³)) to coefficient −27c. In particular two negative coefficients must differ by a rational sixth power.

For the first and second factor both to contribute, r² must be a sixth power, so r is a rational cube. If r>0 the relation to −432s² forces r to have square class 3, giving r=27h⁶; if r<0 the relation forces −r to be square, giving r=−h⁶. Rescale t to set h=1, and the match to the second coefficient gives s=1/4 up to cubes in either case. For the first and third factor, s is r times a cube and r/432 must be a sixth power or −27 times one. This gives r=432h⁶ or −11664h⁶, and s=2 modulo cubes after rescaling. The second and third case is exchanged with these by t↦1/t; explicitly s(rt⁶+1) transforms, modulo the sixth power t⁶, into sr(r⁻¹t⁶+1). Neither 432 nor −11664 is a rational cube, so there is no triple intersection.

## The full generic group for r=27 and s=1/4

The explicit basis of ordered (lower,upper) cube roots is

    P=((3t³−1)/2,(3t³+1)/2),
    Q=((1−9t³)/(6t),(1+9t³)/(6t)).

On C the two maps to Y²=X³−27 are (3w,27t³) and (w/t²,1/t³), respectively. Substituting in w(Y±9)/(6X) recovers the pairs. For either pair the quotient upper/lower has degree three; this is the map degree by the commutative diagram with the two cubic quotient maps. The maps are orthogonal under the degree pairing: t↦ωt acts on the first differential t²dt/w² by 1, and on the second dt/w² by ω. Its action preserves the Hermitian form determined by the source Jacobian and target polarization, hence those eigenlines are orthogonal. Thus deg(aP+bQ)=3a²+3b². The determinant of twice this integral degree pairing on P,Q is 36, so any proper over-lattice has index divisible by 2 or 3. For (aP+bQ)/2 with at least one odd coefficient the norm fails to be integral; for (aP+bQ)/3 it would require a²+b²≡0 mod 3, forcing both divisible by three. The group of translations constant and equivariant over Q is trivial, because only the identity of the three infinity flexes is rational. Thus P,Q are a full free basis.

At t=1/4 the rows −P−Q, Q, P−Q give the following positive primitive integral six-root strip; the entries are displayed before cubing.

| Lower root | Upper root |
|---:|---:|
| 12597 | 6122883 |
| 5556265 | 7374679 |
| 734973 | 6126411 |

To test actual positive completions, pure_sextic_search.py specializes at all reduced t=a/b with 1≤a,b≤7 and 3a²≥b². Take an initial pair of rows among P,Q,P±Q,2P±Q,P±2Q, allowing overall sign reversal on an elliptic point to obtain positive roots. For each positive distinct four-entry core, vary both the third row in the P,Q span and the third column in the span of its two old opposite-axis column points, each coefficient between −8 and 8. The helper routines from picard_corner_search.py test cube residues of the ninth corner then verify surviving rational numerators, denominators, signs and distinctness exactly. Over 25 parameter values this gives 281 positive cores, 22,984,676 coefficient pairs, and 83,226 modular survivors, all excluded by exact arithmetic. This finite test does not determine rational specializations beyond the specified spans and ranges; the exhibited strip still has an unresolved unrestricted third column.
