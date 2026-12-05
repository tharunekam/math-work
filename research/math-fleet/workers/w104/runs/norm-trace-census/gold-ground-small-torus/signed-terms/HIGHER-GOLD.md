# Signed unit-circle shifts for Gold ground powers of unbounded exponent

Write m=2p with p odd, K=GF(2^m), q=|K|, L=GF(q²). Let the ground exponent be b=1+2^c, c even and c≥2, and the unit-circle exponent r=±(2^s±1), with any nonnegative s. The following results hold, also under simultaneous compositional inversion.

1. For every c and p with p≥2c+15, no such power is a four-uniform permutation. Both the ground and unit-circle exponents may grow with the field.
2. For c=2,4,6,8, there is a complete result in *every* even half-degree. At m=2 the four-uniform cases are r≡±1 modulo 5. For m≥4 and c=2 there are none. For c=4,6,8 the only cases are respectively m=6,10,14 with r≡±1 modulo 2^m+1. These powers are the normalized Bracken–Leander power or its conjugate. For 4|m there are no cases for any even c, since the ground derivative or the ground permutation criterion rules them out.

The c=2 proof is SIGNED-TERMS.md. We give the general proof for c≥4. A valid ground restriction requires gcd(c,m)=2, so all targets with Tr_(K/GF(4))(y)=1 already have four ground inputs. By conjugation and by 2^m≡−1 on the unit circle we can take 0≤s<m. All residue conditions in this note are simultaneous on the same power.

## The outer ranges

Write Q=2^p and D=2^(c−1). For s≥1 let S be the sum of the first s binary Frobenius powers of z. At a trace-one norm z, the two physical nonground inputs have derivative
```
z^D(S+δ)/z^(2^(s−1)),
```
where δ is one for the plus sign and zero for the minus sign. This extends the derivation in SIGNED-TERMS.md by replacing z² with z^D.

At s=0 the unit case normalizes to unit-circle exponent one and ground bits m−1 and c−1 modulo m. Both positions are odd. If they coincide the ground derivative is constant; otherwise the norm-kernel obstruction excludes the lift. At r=1 the all-even dyadic classification requires c≡p+1 modulo m, which cannot hold under p≥2c+15. At s=c the two unit-circle signs up to conjugation give binary ambient exponents 1+2^c and q+2^c. In a degree divisible by four a sum of two binary Frobenius exponents cannot give a four-uniform permutation: its kernel order for a nonempty derivative fibre is 2^gcd(e,2m), where e is the bit-position difference, while permutation requires (2m)/gcd(e,2m) odd. Coincident bits give a single Frobenius.

If 2≤s<c, put H₀=2^(s−1). The phase exponent polynomial F=z^(D−H₀)(S+δ) has degree D. The odd exponent D−H₀+1 occurs above D/2 and exceeds one. It survives Artin–Schreier reduction for every nonzero scalar in GF(4) even after adding εz. For s=1 and δ=1 the odd exponent D−1 gives the same argument. The eight-character ground test of ../GOLD-CHARACTER-BOUNDS.md therefore has the trivial character as its only constant phase, rank sum at most 6(D−1), and at most seven regular omissions. It is positive for p≥c+3. For c<s≤p−2 one has r≥b+5. The odd pole at zero survives by the k or k−1 argument in ../GOLD-CHARACTER-BOUNDS.md. The pole order there is at most (r−b)/2 and the pole order at infinity at most D, giving total rank at most 3(r−1). As r≤Q/4+1, the estimate q−8−3(r−1)√q is positive. For s≥p+c+3 put t=m−s. Rotation by 2^t leaves the positive even weight-two ground exponent b'=b·2^t without wrap and a torus exponent ±(2^t∓1). Since t≤p−c−3, one has b'≤(1+2^(−c))Q/8≤Q/6. The even-ground bound covers every representative ≥3; a torus exponent one has two nonzero ground bit positions and is excluded by the dyadic theorem.

## A bounded midpoint calculation for arbitrary c

The remaining offsets s=p+k have −1≤k≤c+2. Repeat the line z=(a+ω)^4 of SIGNED-TERMS.md, with a∈GF(Q), ω²+ω=1, v=a+ω² and τ the absolute trace of a. Put u=k+1, H=2^u, T=2^(c+1), and C=τ+cₚ+δ; here C is either ω or ω². The same finite-field derivation yields
```
F(v)=(v^T+1)v^(−H)B(v),   B(v)=C+v+v²+Σ_{j=0}^u v^(2^j).
```
For each λ≠0 in GF(4) form the binary pencil λF(v)+conjugate(λF)(v+1)+εa. At v=0 only the first rational summand can have a pole.

* For u=0,1,2 the finite principal part has only the nonzero term λC v^(−H).
* For u≥4 the coefficient of v^(−H+4) is λ. Its odd pole order after reduction is H/4−1≥3. Every negative exponent is divisible by four (T≥32). The largest pole order before reduction is H; among monomials with that odd part the only possibility is H−4. The terms containing the factor v^T cannot yield H−4 since T>4. This gives a surviving odd pole.
* At u=3 the negative terms are λC v^(−8) and λv^(−4). They reduce to one term with coefficient (λC)²+λ, vanishing only at λ=C. For that λ the polynomial part contains λv^(T−4); after a fourth root its degree is the odd number T/4−1, at least seven. All the other terms after Artin–Schreier reduction have strictly smaller degree: T−8 reduces to T/8−1 and T to one. The conjugate term at v+1 adds its squared leading coefficient. The resulting coefficient λ+λ² is one, so the phase still has an odd pole at infinity.

Hence each nontrivial character is nonconstant, including the single phase εa with λ=0, ε=1. Its constant-character sum is exactly one. Each pole at v=0 or 1 has order at most H. The pole at infinity has order at most T+1 (at u=0 the degree of B is two, otherwise it is at most H). Thus the total twice-genus for the six λ≠0 phases is bounded above by 6(2H+T+2), at most 108·2^c+12. The correction from finite-domain omissions is at most seven. The number of suitable parameters in each chosen trace class satisfies
```
8N ≥ Q−(108·2^c+12)√Q−7.
```
For p≥2c+15 this is strictly positive. Each successful parameter gives two distinct nonground inputs in addition to four ground ones. This completes the unbounded assertion.

## Exact closure of the first four ground exponents

For c=4,6,8 the actual sums of the curve ranks over all middle offsets and both signs are bounded by 378, 1530, 6138 respectively, as verified in the executable four-element coefficient calculation. In each case the omitted regular endpoints cost at most seven. These bounds cover odd p≥19,23,27 respectively, and the outer-range inequalities above hold throughout those ranges.

All smaller odd p were checked at the original exponents. When the ground derivative kernel already exceeds four, the whole row is excluded. Other cases use noninvertibility, the explicit single-Frobenius torus theorem, the ambient binary-weight-two observation, the complete degree-twelve table, or one of 870 direct six-input packets. The latter independently checks all 5220 original values using a quadratic tower over GF(2^p). The ground kernel and the Artin–Schreier roots are computed by exact linear algebra. At p=3 the extra previously listed torus residues ±4 in the b=5 or b=257 fixed-residue census are never ±(2^s±1) modulo 65, as is checked by the six possible shifts. At m=2 the direct GF(16) check is unchanged. Consequently the only remaining valid r=±1 with m≥4 has c=p+1 at the stated three degrees.

Run `node higher.mjs` for all remaining physical witnesses and the finite pencil ranks. Each row file records the actual d, output, and six original inputs in decimal, together with its polynomial model. The large-degree argument is a symbolic proof independent of the finite samples.
