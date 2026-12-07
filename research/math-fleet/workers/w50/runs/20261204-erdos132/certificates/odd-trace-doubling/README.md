# Elementary Galois proof for all odd regular cores

This supersedes the use of the Beukers–Smyth 44-point estimate in 7291f26836a7eb7148459f4a268e40eb1f24fc37. The full rigidity and rare-distance conclusions now use only elementary field and polynomial arguments for every odd order q≥17, together with the six exact computations at q=5,7,9,11,13,15. It also gives two independent incidence bounds for every odd q.

## Three matched cosine traces determine the affine map

Let ζ be a primitive q-th root of unity, q odd, K=Q(ζ), and Cq={x+x⁻¹:x∈μ_q}. Since 2 is invertible modulo q, the cyclotomic automorphism σ of K taking ζ to ζ² satisfies σ(X)=X²−2 for every X in Cq.

Suppose three distinct X in Cq and their affine images Y=aX+b lie in Cq, with a≠0 (initially a,b may be arbitrary complex numbers). Two of the matches put a,b in K by subtraction and division. Applying σ to Y=aX+b gives
```
(a²−σ(a))X² + 2abX + b²−2+2σ(a)−σ(b) = 0.
```
Three distinct roots of this quadratic force all coefficients to vanish. Thus b=0; the constant coefficient gives σ(a)=1, hence a=1. Every nonidentity nonconstant affine map has at most two matched trace values. This applies equally to negative real scalars: the minus sign is kept in a, while X and Y are always actual q-th-root traces.

## At most four old-chord spokes from a nonunit outsider

Take any observer z in the complex plane, z≠0, |z|≠1. A spoke from the unit root x to z equals a positive old chord precisely when for some q-th root y
```
y+y⁻¹ = A+Bx+C/x,   A=1−|z|², B=conjugate(z), C=z.
```
If at least three distinct x match, the three values x(y+y⁻¹) interpolate the coefficients of the polynomial Bx²+Ax+C over K. All three coefficients therefore lie in K, even if nothing about the original coordinates was assumed. Apply σ and use σ(x)=x² and the trace identity to obtain a polynomial equation in the original x:
```
(B²−σ(B))x⁴ + 2ABx³ + (A²+2BC−2−σ(A))x² + 2ACx + C²−σ(C) = 0.
```
Its cubic coefficient 2AB is nonzero. All old-chord anchor sites are distinct roots of one nonzero polynomial of degree at most four, so there are at most four of them. No commutation of σ with ambient complex conjugation is needed. At a noncore unit observer there are no old circular chords, by the two endpoints of a chord on a unit circle.

## Consequences for a polygon and its center

Write q=2m+1. With at most q+1 total labels there are at most m+1 fresh squared lengths. Any nonaxial observer would see q different lengths at the circular sites and must hit at least m old ones. At most four are circular chords, and at most one further distinct spoke is the radius-one label. Thus all observers are on reflection axes as soon as m≥6. For odd q every such nonzero observer rotates to a unique signed real parameter b. Its angular bank is P_b=1+b²−b Cq of size m+1. The old positive chords belong to 2−Cq, so |P_b∩O|≤3 for b≠1 after accounting for radius one. The identity affine correspondence between P_b and 2−Cq would require b=1 and equality of constants. For any unequal signed b,c the affine map relating common elements of P_b and P_c is nonidentity, so there are at most two shared values. It follows that two different outsider parameters need at least 2(m+1)−3−3−2=2m−6 fresh values. For m≥8 this is greater than m+1. Consequently all outsiders are in one signed orbit.

For k occupied sites in that orbit, at most two angular values are old internal chords and at most two are chords of the secondary ring, by scaling and applying the same affine theorem to the signed parameter 1/b. Removing the two possible center labels leaves at least m−5 purely cross-ring values. Each has between one and 2k≤q+1+k occurrences. For m≥8 this gives at least three rare distances if any outsider is present. If the core stands alone, all its labels have multiplicity q. The even singleton argument at population 2q+4 is the one in the marked-core transfer.

The six remaining orders have the reproducible BigInt characteristic-zero and checked finite-field certificates in `../all-odd-polygon-center/`, including both the three-anchor and two-anchor reconstructions needed for q=5. Thus for every odd q≥5 the sharp maximum under q+1 distances is 2q+1, and every population from q+1 through 2q+4 obeys the Erdős two-rare assertion. The previous 34-order replay and the independent torsion-curve argument also remain valid.
