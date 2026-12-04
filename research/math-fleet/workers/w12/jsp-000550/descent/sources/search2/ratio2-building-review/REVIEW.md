# Ratio-two cubic norm kernel and the two elliptic classes

Let \(\Omega\) be the splitting field of the ratio-two sextic, with \(G=S_6\). Write \(F,K,B,J\) for the degree-45 flag field, degree-15 pair field, degree-15 matching field, and degree-36 field of a natural and outer point, respectively. Use \(S=\{2,3,5,509\}\) and all places above it for squareclasses with even valuation outside \(S\). The earlier projector packet establishes that the Steinberg idempotent \(e\) gives an isomorphism \(eF(S,2)\simeq eJ(S,2)\) with dimension \(19+c\), where \(c\) is the unresolved dimension of the corresponding fine unramified character space.

## The incidence splitting

In the binary permutation modules, let \(A,L\) be the incidence inclusions from pairs and matchings into the 45 flags. Each flag consists of a matching and one of its three pairs. Put \(V=(1+AA^t)L\), \(N=V^tV\), \(R=NV^t\). Put \(a=1+\mathbf 1\mathbf 1^t\) on matchings, the projection to coefficient sum zero since 15 is odd. Our script constructs all orbits and the 144-term five-cycle projector directly. It verifies on every basis column
\[
 A^tA=1,\quad A^tV=0,\quad RV=N^2=a,\quad aR=R,\quad
 AA^t+VR+e=1,\quad A^te=Re=eV=0 .
\]
The three summands on the flag module have ranks 15, 14 and 16.

To obtain the field maps, view \(K^\times\), for example, as equivariant functions on pairs with values in \(\Omega^\times\). Each displayed equivariant matrix acts on the coordinates by the product of the indicated entries. Thus \(A\) acts as restriction and \(A^t\) as norm. This is the contravariant integral permutation-lattice construction applied to the transposes. Lifting congruences modulo two changes the resulting multiplicative map by a square in the target **field**: the even matrix difference divided by two is still integral and equivariant. Every orbital correspondence acts by extension, conjugation, and norm; these preserve the specified unramified-away-from-\(S\) squareclasses. On the matching field \(a\) projects to the norm kernel of \(B/\mathbb Q\), because restriction splits that norm and the degree is odd. Consequently
\[
 \ker(N_{F/K})\simeq
 \ker\bigl(B(S,2)\to\mathbb Q(S,2)\bigr)\ \oplus\ eJ(S,2).
\]
The inclusions in the flag field are \(V\) on the first summand and the earlier projected correspondence on the second. The matching field has 11 archimedean places and \(3+9+2+4=18\) primes above \(S\). Its odd class number gives \(\dim B(S,2)=29\). The split rational norm has rank five, hence the dimensions are \(24\) and \(19+c\). This is the full global norm kernel before imposing the local elliptic Selmer conditions.

## The two Kummer classes for one fixed root-field class

Fix one of the two admissible original root-field classes, its quartic cover and the basepoint \(O=(T_0,q)\). Let \(A=(T_0,-q)\) be the opposite point, viewed in the elliptic group with origin \(O\). The remaining four branch roots are \(r_1,\dots,r_4\). A point \(P\) above a rational direction \(T\) in the same **root-field** class gives, for the four embeddings, \((T-r_i)/(T_0-r_i)=s h_i^2\) in \(\Omega\), with a common rational scalar \(s\). Homogeneous denominators change this common scalar only. Knowing the pair-field twist alone would not give these four identities.

Over \(\Omega\), the functions \(f_{ij}(T)=(T-r_i)(T-r_j)\) have divisors twice \(W_i+W_j-I_+-I_-\). These divisor classes are exactly the three nonzero elliptic two-torsion points after identifying complementary pairs. Both infinities as a degree-two divisor are defined even if they are conjugate. Evaluating on \(P-O\) gives \(s^2(h_i h_j)^2\). The Kummer pairing with each two-torsion point is therefore zero over \(\Omega\): choose \(2Q=P-O\), apply the defining divisor function of its paired torsion point, and use the Weil pairing to identify the two coordinates of the Kummer cocycle with these squareclasses. This is the usual function-evaluation description of two-descent on a split elliptic curve. It requires no division by the quartic ordinate. At either base sign the values are one. No finite rational direction is a branch root because the sextic is irreducible over \(\mathbb Q\). Neither twist has a \(K\)-rational infinity point by the earlier exact quartic check, and infinity does not represent a positive finite-center ratio. Exceptional denominators of the birational elliptic chart do not affect divisor evaluation on the projective quartic. [Schaefer, *2-descent on the Jacobians of hyperelliptic curves*](https://doi.org/10.1006/jnth.1995.1044)

Inflation–restriction identifies the kernel on elliptic two-torsion cohomology with \(H^1(C_2\times S_4,V)\), where \(V=E[2](\Omega)\) is the natural two-dimensional binary module of the \(S_3\) acting on the three pair partitions. The first \(C_2\) is trivial on \(V\), while \(V^{S_4}=0\). Thus restriction to \(S_4\) identifies this first cohomology with \(H^1(S_4,V)\). For \(S_4=V_4\rtimes S_3\) the group \(V_4\) acts trivially, and the positive cohomology of \(S_3\) on \(V\) vanishes by restriction to its odd-order normal \(C_3\), whose invariants are zero. Therefore \(H^1(S_4,V)=\operatorname{Hom}_{S_3}(V_4,V)\) has dimension one. Our independent binary calculation verifies every cocycle equation on the 48-element group; its cocycles have dimension three and its coboundaries dimension two.

Equivalently, the cubic Kummer algebra uses the subgroup of order 16 stabilizing one partition, isomorphic to \(C_2\times D_8\). The squareclass kernel of becoming square in \(\Omega\) is its group of binary characters, of dimension three. Corestriction to the pair stabilizer maps onto its two-dimensional character group since restriction is a section modulo two for this odd relative degree. The norm kernel in these characters thus has dimension one, in agreement with the independent cohomology calculation.

The anchor is nonzero in \(E(K)/2E(K)\). If \(2R=A\) with \(R\) rational over \(K\), then the fiber involution \(R\mapsto A-R\) fixes \(R\), making it one of the four ramification points of the quartic. The complementary four roots form a transitive \(S_4\)-orbit, so none is \(K\)-rational. Both the identity and the anchor are in the specified root-fiber at \(T_0\). Consequently all points satisfying the full root-class hypothesis lie in precisely two candidate cosets, \(2E(K)\) and \(A+2E(K)\). This restriction makes no assertion about the rank or the elements of \(2E(K)\); it does not extend the known-subgroup rational-direction classification to the whole elliptic curve.

## Replay

Run `python3 verify.py | cmp - verify.json` and `sha256sum -c REVIEW_SHA256SUMS`. The combinatorial and group-cohomology replay uses only the Python standard library. The arithmetic input for \(c\) and the unit count remains as stated in the earlier Steinberg projector packet, whose digest is included in the dependency receipts.
