# A uniform polynomial-height exclusion in every even half-degree

Let m be even, q=2^m, and choose a real power S=2^s (with s a positive integer) such that 1≤u,D≤S are odd. Suppose

    m ≥ 96s + 184.

For every 1≤a<m, a power on GF(q²) with exponent d≡u (mod q+1) and d≡2^aD (mod q−1) cannot simultaneously be a permutation and have differential uniformity four. For u=1 this also holds at a=0. Equivalently, in this whole range both odd cores may grow as a fixed positive power of the half-field size q. The qualification on rotation for u>1 remains essential to the proof. We also allow a negative torus residue by conjugating the ambient output by q.

## A uniform choice of ground curve

If D=1 the derivative on the ground field is constant. For a nonexceptional D choose the binary-defined nontrivial component of the planar four-input curve from NONEXCEPTIONAL-ALL-ROTATIONS.md. The exceptional-number classification supplies its existence for each D, and the degree bound below is independent of that classification's field-size estimates. If D is a Gold or Kasami number of index j, write g=gcd(j,m). Coprime j is odd in even m, and both corresponding D are divisible by 3, excluding a ground permutation. For g≥3 there are already 2^g ground inputs at one, since the subfield power is a Frobenius. When g=2 use the smooth pair (0,λ) for λ∈GF4 outside GF2, yielding a geometric component over GF4 as in FIXED-GROUND-NECESSITY.md. In the quadratic descent the two ground factors are the component and its 2^(m/2)-Frobenius conjugate. The preceding general-torus independence proof applies unchanged.

Put P=D−1. The chosen component has plane degree ≤P, normalization genus ≤(P−1)(P−2)/2, and degree e≤P² of its output y=F_D(x). All zeros of y are simple. At most e+3P geometric normalization points must be excluded: the zeros of y, the points above the line at infinity, and the two physical diagonal lines. Each transverse or tangent branch over one of the three lines contributes at least one to its intersection with the component; none of these lines is the component itself. These are the only exclusions required of the ground labels.

## Tail constants

For the rational conic cover of INDEPENDENT-TORUS-ROTATIONS.md, write G(t)=t^(2^aD−u)P_u(t)^2 on the low side, or G(t)=t^(D−u2^(m−a))P_u(t)^(2·2^(m−a)) on the high side. Denote its degree by h. The AS input cover t=z²+z+η has degree two. The geometric product of C with the z-line over y is integral by the ramification argument there for u>1 and its simpler monomial version for u=1, as long as the maintained break at infinity is <1. Its arithmetic genus in C×P¹ is 1+2h(g_C−1+e)−e, bounding its normalized genus by 1+3hS². At most 2h(e+3P) geometric points are removed. Thus q^(1/2)≥16 S²(h+1) gives a surviving K-point. Indeed 2g≤2+6hS² and the Hasse–Weil margin exceeds the deleted count. The respective degrees obey h+1≤3 S·2^a and h+1≤3 S·2^(m−a). Writing p=m/2, these inequalities cover |a−p|≥3s+7 on the appropriate side.

For u=1 and a=0 the positive Kummer model uses t equal to the odd part of D−1, of size ≤S. Apart from Gold t=1, which is handled below, the small-positive-Kummer lemma establishes integrality; the same product-of-curves degree and genus bound applies.

## The central surface

In |a−p|<3s+7 the quantities of the quadratic split construction satisfy A≤64 S⁴, B≤64 S³. In affine coordinates impose the two plane equations of the ground components (each degree ≤S) and the two crossed equations

    y₁ t₂^(uB) = t₁^A P_u(t₂)^(2B),     y₂ t₁^(uB) = t₂^A P_u(t₁)^(2B).

Each has degree ≤256 S⁴, since y has polynomial degree P in its ground x-coordinate and deg(P_u)≤u/2. Impose w²+w=t₁+t₂+η and one equation v·G₀=1, where G₀ is the product over both labels of tᵢP_u(tᵢ)yᵢ(xᵢ+x′ᵢ)(xᵢ+x′ᵢ+1). Its degree with v is ≤8S. This guard retains all physical inputs and is invariant under interchanging the two conjugate factors. For u=1 the generic Kummer surface argument in ALL-ROTATIONS.md applies to these same equations; for u>1 use the disjoint branch loci. The H-defined geometrically irreducible component dominating the parameter plane therefore has degree δ≤2^20 S^11 by Bézout. No points of that affine component need be deleted. A linear change to rational descent coordinates preserves degrees.

Cafure–Matera Theorem 7.1 gives a point as soon as Q=2^p≥16 δ^(13/3). Indeed Q>6δ², and the relative errors are bounded by 1/(4δ^(1/6)) and 5/16. Since δ≤2^(20+11s), it suffices that p≥4+(13/3)(20+11s). The displayed m≥96s+184 implies this inequality. Thus the size cutoff is independent of the two cores and the admissible rotation.

## The positive-unit high-tail exception for Gold

The high-tail pole D−2^(m−a)=1 can only occur for D=v+1, v=2^j, a=m−j. For u=1 this is an antipodal cubic with index m−j−1; its possible Bracken–Leander alignment m=2j+2 is excluded by the displayed size assumption. When also covering a=0, Gold u=1 gives the same earlier antipodal theorem with index j−1, whose alignment forces m=2j−2. These claims refer to the full even-half-degree result in runs/quadratic-census/ANTIPODAL-CUBICS.md.

For u>1 use the explicit additive Gold equation instead of a ramified compositum argument. In this case the ground x-coordinate solves

    x^v+x = t^(1−v(u−1)) P_u(t)^(2v) +1,     w²+w=t+η.

Over algebraically closed constants the nonzero characters of the first additive extension are λ times its right side for λ∈GF(v)×. They have odd pole order v(u−1)−1 at t=0, and adding t leaves that pole. The separate t-character has a simple pole at infinity. Thus all characters are nontrivial, and the compositum has geometric degree 2v. Its conductor bound gives genus ≤v(v(u−1)+2)+1≤2S³: every character with λ≠0 has conductor sum ≤v(u−1)+2, including at most a simple pole at infinity, and the independent t-character has conductor two. Remove the points over zero, infinity, and finite roots of P_u, at most 2v(2+u/2). Hasse–Weil under the displayed size bound easily supplies an actual point. In the remaining g=2 case, the four GF4 translations of x give four distinct ground inputs; the trace-one conic supplies two nonground ones. This finishes the uniform theorem.

This is a restriction on a region of CRT residues and rotations, not a count of the full A401119 sequence. Its source dependencies are the earlier independent-torus, nonexceptional-ground and antipodal proofs. The exponent 1/96 and additive constant 184 are explicit conservative bounds and have not been optimized.
