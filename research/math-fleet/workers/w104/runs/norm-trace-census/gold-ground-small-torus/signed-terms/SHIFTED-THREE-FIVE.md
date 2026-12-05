# All powers of two shifted by three or five on the unit circle

Let m be even, q=2^m. On GF(q²) fix ground exponent five and unit-circle exponent r=±(2^s±j), where j=3 or 5, s≥0, and the signs are independent. The complete list of differentially four-uniform permutations is m=2 with r≡±1 modulo 5, and m=6 with r≡±4 modulo 65. Each congruence is to be intersected with the stated residue family. All other even half-degrees are excluded. The same statement transports under simultaneous compositional inversion.

This proof handles shifts that grow arbitrarily with the field. The exceptional midpoint for j=3 uses a cubic parametrization of the trace-one norms.

## The general power-sum identity

Let K=GF(q), z in K of absolute trace one, and X a root of X²+X=z. Its conjugate is X+1 and both have norm z. Put S=Sₛ(z)=Σ_{i<s}z^(2^i) and Hⱼ=Xʲ+(X+1)ʲ. Then X^(2^s)=X+S. For s≥1,
```
H_(2^s+j)=H_(j+1)+S Hⱼ,
H_(2^s−j)=[z H_(j−1)+S Hⱼ]/z^j.
```
The second identity also holds for negative 2^s−j because neither root is zero. The recurrence H_(j+1)=Hⱼ+zH_(j−1) therefore gives the common physical derivative
```
y=z^((5−j)/2)[z H_(j−1)+(S+δ)Hⱼ]/z^(2^(s−1)),
```
where δ=1 for plus and zero for minus. Whenever Tr_(K/GF(4))(y)=1 and m≡2 modulo four, the four ground inputs with this output supplement the two displayed nonground inputs.

If 4|m the ground restriction is a nonpermutation. Otherwise put m=2p with p odd, Q=2^p, and reduce s modulo m up to the two torus signs. First suppose p≥15. At s=0 the nonzero absolute representatives are 2,4,6. The dyadics 2 or 4 cannot match the required ground-five Bracken–Leander position at these degrees. For r=6 the squared physical derivative is z^(5−6)H₆(z)²=z^(−1)+z³. All six nontrivial scalar phases retain an odd pole. Their combined rank is at most 24, so the ground trace test succeeds. For 1≤s≤p−2 one has |2^s±j|≤Q/4+5≤Q/3; apply the ground-five small-residue theorem. For p+5≤s<m put t=m−s. After rotating by the 2^t power, the residues are b'=5·2^t and r'=±(j·2^t∓1). Their positive magnitudes satisfy max(b',|r'|)≤5Q/32+1≤Q/6, and |r'|≥5. The even-ground bound excludes them.

## The straight line and its exceptional case

Use the line z=w⁴, w=a+ω, v=w+1 for a∈GF(Q) and ω²+ω=1. For s=p+k, −1≤k≤4, write H=2^(k+1) and B=S+δ as in SIGNED-TERMS.md:
```
B=τ+cₚ+δ+v+v²+Σ_{i=0}^{k+1}v^(2^i),   τ=Tr(a).
```
For j=3 the numerator of y in the parameter v is 1+v⁸+(v⁴+v⁸)B. For j=5 it is 1+v⁴+(1+v⁴+v⁸)B. The denominator in either case is v^H. For j=5 the eight-character pencil has the same positive bounds as the signed-one result: least A per k is 1,1,1,2,1,1; greatest rank sum is 68,30,18,12,42,90. For j=3 the same bounds hold except that some signs have zero main term at k=2. The remaining five offsets retain a positive main term. These are exact reductions in the four-element coefficient field, with endpoint cost at most three. The resulting counts are positive whenever p≥15.

## A cubic parametrization for j=3, s=p+2

Put w=a+ω, t=w³+ω, g=t^Q=(a+ω²)³+ω² and z=t⁴. Since t+g=a²+a+1, the absolute trace of z is one for every a. Writing t=a³+a+1+ω(a²+a+1) shows
```
Sₚ(t)=Tr(a³)+a+1+cₚ.
```
Indeed the coefficients of the conjugates of a in Sₚ(ω(a²+a)) telescope to Tr(a)+a; the binary trace of a³+a+1 supplies the other terms. Write τ=Tr(a³). Adding the missing first two terms and the four final terms then gives S_(p+2)(z)=τ+cₚ+1+a⁴+g⁴+g⁸. With C=τ+cₚ+δ+1, the fourth root of the required physical derivative is the rational function
```
G(a)=P(a)/g(a)²,
P(a)=t(a)²+(a+C+g(a)+g(a)²)t(a)(1+t(a)).
```
A fourth root preserves the required relative trace. The binary phase now includes εa³ and λG(a)+conjugate(λG)(a) for λ∈GF(4). The cubics t and g are relatively prime and g is separable. This follows from t+g=a²+a+1 (neither of its two roots is a common zero) and g'=(a+ω²)², whose only root is not a zero of g. Consequently none of the six possible finite poles is rational over GF(Q), since for a in that field t and g are conjugate and would have to vanish together.

At a zero of g the conjugate rational phase is regular. After Artin–Schreier reduction the simple coefficient from λP/g² can vanish at every such zero only if
```
g divides λ(P')²+P(g')².
```
This follows by expanding at a simple root: the double coefficient is λP/(g')² and the simple coefficient is λP'/(g')². Their reduced simple coefficient is the latter plus the square root of the former. For λ=1,ω,ω² these three remainders are all nonzero for both possible C. With coefficients encoded as 0,1,ω,ω²=0,1,2,3 and written low to high, the remainders at C=ω are [3,3,1], [1,1], [2,2,2]; at C=ω² they are [2], [2,0,1], [2,0,3]. Thus every nonzero λ gives a geometrically nonconstant phase. The remaining nontrivial character εa³ has one pole of order three.

After reduction there are at most six finite simple poles and a possible pole of order at most five at infinity: before reduction the latter has order at most six. Each of the six scalar phases therefore has twice-genus at most 16. Adding the twice-genus two of the a³ phase gives 8N≥Q−98√Q−7 in each chosen τ class. This is positive for odd p≥15. The curved construction removes the last middle exception.

## Direct finite fields

For p=3,5,7,9,11,13 all residues are tested directly. The dyadic cases are covered by exact normalization and the previously classified endpoint; residues ±9 are covered by the eight-input 7−2q proof. The 279 remaining rows in finite-fields.json have six distinct original inputs apiece; the independent tower exponentiations recheck all 1674 derivative values. The sole nontrivial positive for either j occurs at p=3 and r=±4. The GF(16) result is the complete four-exponent enumeration in ../ground-five/small-fields.json. Both the exact polynomial reductions and an independent check of the cubic parametrization at every parameter through p=15 are in check-offsets.mjs.
