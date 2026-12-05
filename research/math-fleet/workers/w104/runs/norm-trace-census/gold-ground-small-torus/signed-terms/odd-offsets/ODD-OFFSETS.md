# Bounded odd offsets of any Frobenius in the ground-five family

Let q=2^m with m even. On GF(q²) prescribe ground exponent 5 and unit-circle exponent r=±(2^s±u), with s≥0, both signs independent, and u any positive odd integer at most 63. The complete four-uniform permutation list is m=2 with r≡±1 (mod 5), and m=6 with r≡±4 (mod 65), intersected with the stated residue family. All conclusions transport to the simultaneous reciprocal of the two residues. The offset bound is uniform in s and m.

Conjugation fixes the ground residue and changes r to −r, and 2^m≡−1 modulo q+1, so take 0≤s<m with the inner signs retained. If 4|m the ground power is a nonpermutation. Otherwise set m=2p and Q=2^p, where p is odd.

## Outside the middle range

First assume p≥23. At 1≤s≤p−2 the absolute representative is ≤Q/4+63≤Q/3; every positive odd representative here is covered by ../../ground-five/GROUND-FIVE.md. For L=ceil(log₂(6(max(u,5)+1))) and s≥p+L put t=m−s. Rotation by 2^t gives ground exponent 5·2^t and absolute torus representative |u·2^t±1|. Both are ≤Q/6. If the torus representative is at least three, the even-ground bound from ../../GOLD-CHARACTER-BOUNDS.md applies. The remaining case is u=t=1 with representative one, where 5·2 is outside the unique Bracken–Leander position at these m.

When s=0 the nonzero representatives r=|1±u| are even, at most 64. Pure dyadic representatives follow by the ground-five dyadic classification. Their possible shifts are at most six and cannot reach the Bracken–Leander position at p≥23: the normalized two-bit ground support has cyclic gap two, while the required gap is p−1. For the other r write r=2^v h with odd h≥3. If H_j=X^j+(X+1)^j on X²+X=z, its constant and top coefficients for odd h are both one, in degrees zero and (h−1)/2. This follows inductively from H_0=0, H_1=1, H_(j+2)=H_(j+1)+zH_j, or by comparing conjugate powers. The squared physical derivative z^(5−r)H_r(z)^2 has at least two distinct odd exponents because H_r=H_h^(2^v). Each phase with nonzero scalar retains an odd exponent other than one after adding a multiple of z. Its pole orders at zero and infinity lie within the range −59 to 5, giving twice-genus at most 64. The usual eight-character count on GF(q)* is positive from q−8−384√q>0. A zero torus residue is a nonunit.

## The middle range

It remains to treat s=p+k for −1≤k<L. For z with absolute trace one put S_j(z)=Σ_{i<j}z^(2^i). The identity from ../SHIFTED-THREE-FIVE.md holds at every odd u:
     
    F(z)= z^((5−u)/2) [z H_(u−1)(z) + (S_s(z)+δ) H_u(z)] / z^(2^(s−1)).

Here δ=1 for the plus sign and zero for minus. A root X of X²+X=z lies outside the ground field and produces this value of the actual derivative. If Tr_(GF(q)/GF(4))(F)=1, it joins four distinct ground inputs.

Use a variable a in GF(Q) and ω²+ω=1. The first parametrization is t=a+ω; the second is t=(a+ω)³+ω. Put g=conjugate(t), meaning that coefficients in GF(4) are squared while the variable a is fixed. Thus g(a)=t(a)^Q on GF(Q). In both cases z=t⁴ has absolute trace one. Indeed t+g equals one or a²+a+1, respectively. For the first curve take τ=Tr(a) and for the second take τ=Tr(a³). Set cₚ=ω if p≡1 mod 4 and ω² otherwise. The formula for S_p(t) is τ+cₚ in the first case and τ+a+1+cₚ in the second, as shown in ../SHIFTED-THREE-FIVE.md. For every required k,
     
    S_(p+k)(t⁴) = S_p(t)+t+t²+Σ_{i=0}^{k+1}g^(2^i).

The denominator z^(2^(s−1)) becomes g^(2^(k+1)). Consequently F is an explicit rational function over GF(4). The finite zeros of t and g are outside GF(Q): for the straight parametrization these are ω and ω²; in the cubic case a rational zero would force t=g=0, impossible since t+g=a²+a+1 and neither root is a common zero. The two cubics are separable and all their roots lie in GF(64), since z³=ω and its conjugate have no root in GF(4). Poles can occur only at those finite points and infinity.

## Exact character bounds

On GF(Q) use the eight characters indexed by ε∈GF(2), λ∈GF(4). Their phases are εa or εa³ plus λF+conjugate(λF), and their external signs are (−1)^(ετ+Tr_(4/2)(λ)). Select a value of τ and a parametrization separately for each (u,k,p modulo four,δ). In the pole expansions over GF(64), replacing c/(a−α)^(2e) by √c/(a−α)^e gives the same Artin–Schreier class. Apply the same operation to the polynomial part at infinity. The simultaneously reduced partial fraction sum is Frobenius-invariant because the operation commutes with coefficient conjugation and permutes entire sets of poles. Thus it changes the original binary phase by h²+h for an h rational over GF(2), except for the explicitly retained constant. A constant binary phase adds its sign to A. For a nonconstant phase with reduced pole orders e_i, add Σ(e_i+1)−2 to B. Add one to E if infinity is regular. The Hasse–Weil bound gives

    8N ≥ A Q − B√Q − E.

All 1,136 cases have A≥1, B/A≤1530 and E≤3. The right side is positive for all p≥23. Six selections use the cubic parametrization, at offsets 3, 7 and 13. The remaining selections use the straight line. pencil-bounds.json records every choice. The verifier recomputes the Laurent coefficients from the rational functions and checks each individual bound.

## Small fields

The finite checks cover every odd p from 3 to 21, every admissible s, both signs δ, and all 32 offsets. Of the 15,360 indexed cases, 3,798 are nonunits, 262 reduce to excluded dyadic placements, 111 use the separate ±9 obstruction, and 11 are Bracken–Leander placements in half-degree six. For the remaining 11,178 indexed cases there are six explicit physical inputs per case; repeated exponents in the same field use a single record. Original inputs and outputs are in the CSVs. The field basis and quadratic tower are specified in models.json. The verifier enumerates every indexed residue, checks its category and independently evaluates every distinct stored input at both x and x+1. The GF(16) endpoint is the direct enumeration in ../../ground-five/small-fields.json.

Run `node check.mjs` to verify the finite certificates and every selected pencil bound. These are exact mathematical and computational certificates; their status is separate from the upstream parent reduction.
