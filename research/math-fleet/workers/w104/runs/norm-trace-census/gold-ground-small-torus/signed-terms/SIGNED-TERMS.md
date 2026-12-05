# Complete exclusion for ground exponent five and two signed unit-circle terms

Let m≥2 be even, q=2^m, K=GF(q), L=GF(q²). Suppose a power on L has exponent five on K* and exponent r=±(2^s±1) on the subgroup of order q+1, for any s≥0 and independent signs. In every even half-degree m≥4, no such power is a differentially four-uniform permutation. At m=2 exactly r≡±1 modulo five qualifies. Simultaneous compositional inversion gives the same classification of the reciprocal pair of restrictions.

There is no upper bound on s, the degree or the integer torus representative. Conjugation x↦x^q keeps b=5 and changes the sign of r. Since 2^m≡−1 modulo q+1, it suffices to treat 2^s±1 with 0≤s<m. For 4|m the ground restriction is a nonpermutation. Write m=2p with p odd and Q=2^p. Here q=Q².

## The small and large shifts

At s=0, r=0 is a nonunit. If r=2, postcomposition by an inverse binary Frobenius normalizes the torus to one and gives ground residue 2^(m−1)+2. For m≥6 its two distinct bit positions are odd; the norm-kernel obstruction in the all-even ground-weight-two theorem excludes it.

For 1≤s≤p−2 and p≥13, the odd r=2^s±1 satisfies r≤Q/3. The ground-five estimate in ground-five/GROUND-FIVE.md covers this range. For p+5≤s<m put t=m−s. Postcomposition by the 2^t power converts the torus restriction to ±(2^t∓1), with ground b'=5·2^t. A q-Frobenius changes sign if necessary. Since 1≤t≤p−5, the two distinct ground bits do not wrap, and b'≤5Q/32≤Q/6. For either torus representative ≥3 the even-ground estimate of GOLD-CHARACTER-BOUNDS.md gives a six-input derivative fibre. The possible torus representative one has ground bits in positive positions and is already excluded by the all-degree dyadic theorem.

## The six middle shifts

It remains to take s=p+k, k=−1,0,1,2,3,4. Take ω in GF(4) with ω²+ω=1, put k₀=GF(Q) and use K=k₀(ω). For a∈k₀ set w=a+ω, z=w⁴, v=w+1. The absolute trace of z is one: the K/k₀ trace of w is one, p is odd, and the absolute trace is unchanged by fourth powers. The roots of X²+X=z are therefore outside K. The ground map x⁵ contributes four additional inputs whenever its target y satisfies Tr_(K/GF(4))(y)=1.

Write Sₛ(z)=Σ_{i=0}^{s−1} z^(2^i). A root X of X²+X=z satisfies X^(2^s)=X+Sₛ. Hence H_(2^s+1)(z)=1+Sₛ(z) and H_(2^s−1)(z)=Sₛ(z)/z. The actual derivative at the two roots for the two signs is
```
y=z² (Sₛ(z)+δ)/z^(2^(s−1)),  with δ=1 for + and δ=0 for −.
```
Let τ=Tr_(k₀/F₂)(a), and let cₚ=ω if p≡1 modulo four and ω² if p≡3. The relation w^Q=w+1, and the identity Sₚ(w)=τ+cₚ, give a bounded Laurent polynomial for y:
```
H=2^(k+1),
F(v)=(v⁸+1) v^(−H) [τ+cₚ+δ+v+v²+Σ_{j=0}^{k+1}v^(2^j)].
```
Indeed Sₛ(w⁴) sums the terms of w from Frobenius index 2 through p+k+1. Relative to Sₚ(w) the missing terms are w+w²=v+v² and the added tail consists of the displayed powers of v. The denominator is v^H.

For a fixed binary τ, count those a with absolute trace τ and with Tr_(K/GF(4))(F)=1. If F=U+ωV in k₀(ω), the latter condition is exactly Tr_(k₀/F₂)(U)=1 and Tr_(k₀/F₂)(V)=0. Indeed, the fourth powers permute the binary conjugates in k₀ since p is odd. Expand the three binary conditions with eight characters indexed by ε∈GF(2), λ∈GF(4). The rational phase over k₀ is
```
εa + λF(a+ω²) + conjugate(λF)(a+ω).
```
Here conjugation squares coefficients in GF(4) and fixes the indeterminate a. Its sign is (−1)^(ετ+Tr₄/₂(λ)). Split each finite principal part at its own pole a=ω or ω²; replace a term c/(a−u)^(2j) by √c/(a−u)^j. Expand the polynomial part in a and reduce its even powers the same way. A residual constant changes the character sign by its trace. This yields an explicit finite calculation over four elements for all 48 choices of k, p mod 4, δ, and τ.

For each nonconstant reduced phase with t poles the twice-genus is the sum of the odd pole orders plus t−2. The two possible finite poles are conjugate over F₂, and neither lies in k₀. Hence the Hasse–Weil bound on the sum over all a∈k₀ costs only one regular omission when the phase has no pole at infinity. Sum these twice-genera into B, the endpoint corrections into E, and the signed constant phases into A. If N counts the successful a in the selected trace class, then 8N≥AQ−B√Q−E.

| k | Least A | Greatest B | Greatest E |
|---:|---:|---:|---:|
| −1 | 1 | 68 | 0 |
| 0 | 1 | 30 | 1 |
| 1 | 1 | 18 | 3 |
| 2 | 2 | 12 | 2 |
| 3 | 1 | 42 | 3 |
| 4 | 1 | 90 | 3 |

For p≥13 one has Q−90√Q−3>0, giving an actual six-input derivative for every middle shift. The ranks do not depend on p beyond its residue modulo four. midpoint.mjs both supplies the exact pencil and independently checks the rational reduction against the actual power-sum formula at every a for p=3,5,7,9,11,13,15.

## Completing the small fields

For p=3,5,7,9,11, after discarding nonunits there are respectively 8,14,20,26,32 positive orientations with 1≤s<m. In each degree r=1 is excluded by the earlier dyadic theorem and r=9 by the original 7−2q proof. For all 90 remaining rows the file finite-original.json specifies six distinct points and the common output. The independent tower evaluation recomputes all 540 original derivative values. The single case p=7, s=13 and r=8191 uses a trace-one norm outside the prescribed line, and is checked in exactly the same original field. For p=1, complete enumeration in the 16-element field in ground-five/small-fields.json gives the stated exceptions.

The standard curve bounds, the definition of Hᵣ and the transfer from four ground inputs to six original inputs are given in ground-five/GROUND-FIVE.md. All paths there are relative to the parent directory of this packet. The assertion concerns exponents with the displayed restrictions; an arbitrary relative rotation of two torus bits is additional data.
