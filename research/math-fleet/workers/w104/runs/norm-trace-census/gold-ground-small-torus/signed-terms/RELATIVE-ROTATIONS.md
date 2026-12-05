# Relative rotations of the Gold ground restriction

Let m=2p, p odd, K=GF(2^m), q=|K|, Q=2^p. Suppose a permutation exponent has ground residue b=2^a+2^c, 0≤a<c, taken as a positive integer, and unit-circle residue ±(2^s±1), with arbitrary s. Write L=ceil(log₂ b). If p≥2L+19, the exponent is not differentially four-uniform. This allows both ground positions to vary and need not align either of them to the constant torus bit. It also holds after simultaneous Frobenius rotation to the displayed residues, and after simultaneous compositional inversion. The c fixed relative to the ground field in each individual instance may be unbounded across instances.

The odd b case a=0 follows from HIGHER-GOLD.md, since L=c+1 (and the exceptional c odd cannot give a four-uniform ground permutation in even degree). For a≥1 we give a proof that is uniform in every even b. If the ground permutation can be four-uniform then gcd(c−a,m)=2. In particular its derivative image is Tr_(K/GF(4))(y)=1, with four inputs at every such y, as established in ../GOLD-CHARACTER-BOUNDS.md.

Normalize the two torus signs to 2^s±1 and take 0≤s<m by conjugation. For s≤p−3 both b and r=2^s±1 are at most Q/6 whenever r≥3. Apply the even-ground bound 8N≥q−8−6(max(b,r)−1)√q. For s≥p+L+3 multiply both residues by 2^(m−s), replacing the ground residue by b'=2^(m−s)b≤Q/8 without wrap and the torus by ±(2^(m−s)∓1). Apply the same bound when the new torus representative is ≥3. At r=0 there is no permutation. Normalizing an original torus exponent one cannot yield Bracken–Leander because b is even with two positive positions. An original exponent two gives normalized ground b/2; it is too small to equal 1+2^(p+1). A torus representative one after the large-shift rotation has two positive ground positions. The all-degree dyadic classification therefore covers all these endpoints.

## The middle offsets

Let s=p+k with −2≤k≤L+2. Use ω²+ω=1 in GF(4), a scalar h∈GF(Q), w=h+ω, and v=w+1=h+ω². Set z=w⁸. Its absolute trace in K is one. The pair of roots of X²+X=z gives the original physical derivative
```
y=w^{4(b−1)}(Sₛ(z)+δ)/z^(2^(s−1)).
```
Here δ=1 for r=2^s+1 and zero for r=2^s−1. To see this when b is even, write the CRT exponent d=r+e(q+1); 2e≡b−r modulo q−1. Then z^e=w^{4(b−r)} since 8e≡4(b−r); combine this with H_(2^s+1)=1+Sₛ and H_(2^s−1)=Sₛ/z. This step uses only original powers and avoids choosing an integer half of b−r.

Write u=k+2, H=2^u, τ=Tr_(GF(Q)/F₂)(h), and cₚ=ω or ω² for p≡1 or 3 modulo four. As w^Q=v, the sum Sₛ(w⁸) omits w,w²,w⁴ from the first p powers and adds v,v²,…,v^H. Thus, with C=τ+cₚ+δ+1 in {ω,ω²}, the original derivative is
```
F(v)=(v+1)^{4(b−1)} v^(−H) B(v),
B(v)=C+v+v²+v⁴+Σ_{i=0}^u v^(2^i).
```
For each λ≠0 in GF(4) consider the phase λF(v)+conjugate(λF)(v+1)+εh as in SIGNED-TERMS.md. At v=0 the conjugate summand is regular. Since b−1 is odd, the constant and fourth-degree coefficients of (v+1)^{4(b−1)} both equal one, and every nonconstant exponent in this polynomial is divisible by four.

* For u=0,1,2 the finite principal part has only its term λC v^(−H), which survives Artin–Schreier reduction. In detail B=C+v²+v⁴ for u=0, C+v⁴ for u=1, and C for u=2.
* For u≥4, B has no positive term below degree eight. The term λC v^(−H+4) survives with odd pole order H/4−1≥3. All negative exponents are multiples of four and have order at most H, so there is no other term with that odd part.
* For u=3 one has B=C+v⁸. The finite principal part is λC(v^(−8)+v^(−4)), and its reduced coefficient at order one vanishes only when λC=1. In this case λF(v)=λ(v+1)^{4(b−1)}+(v+1)^{4(b−1)}/v⁸, whose absolute trace equals that of λ(v+1)^{b−1}+(v+1)^{b−1}/v² after taking a fourth root. Its conjugate has the same form with conjugated coefficients and translated variable. The leading term in their sum has coefficient λ+λ²=1 and odd degree b−1>1; the remaining rational terms have degree at infinity at most b−3. Hence even this phase has an odd-order pole.

It follows that the constant phase is the only one in the eight-character expansion. The two possible finite poles have order at most H≤2^(L+4)≤32b, and the pole at infinity has order at most 4(b−1)+3. Bounding each of the six nontrivial λ phases by its twice-genus, and the regular infinity omissions by seven altogether, gives
```
8N ≥ Q − (408b+24)√Q − 7
```
for each prescribed τ. As √Q≥2^(L+9.5)>724b when p≥2L+19, there is a parameter with the required trace conditions. Its pair and the four ground inputs finish the proof.

This necessary condition can be applied to an arbitrary signed pair ±2^i±2^j on the unit circle: rotate either chosen torus bit to the constant position and reduce the simultaneously rotated ground exponent. If either resulting weight-two ground integer satisfies the displayed height bound, the full exponent is excluded. A reciprocal permutation gives the same conclusion with the reciprocals of both restrictions.
