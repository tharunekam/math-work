# Norm correspondences for the ratio-two degree-45 field

For the two remaining ratio-two elliptic covers, the common
two-division field \(M\) has degree 45 over \(\mathbb Q\).
The reported integral correspondences suffice to generate its
complete group \(M(S,2)\) from the complete squareclass groups
of six auxiliary fields. In particular, if all six auxiliary
\(S\)-class groups have odd order, then \(\mathrm{Cl}_S(M)\) has
odd order. The combinatorial identity and these implications
are proved below. At the time of this review, the arithmetic
input for every auxiliary field, particularly the degree-36 one,
and the subsequent Selmer calculation were still outstanding.

## Fields and integral certificate

Write \(\Omega\) for the splitting field of the sextic, with
\(G=S_6\) as established in the preceding ratio-two review. The
degree-15 base field \(K\) fixes an unordered pair of the six
roots. Its stabilizer permutes the remaining four as \(S_4\).
The three nonzero 2-torsion points on the Jacobian of the quartic
correspond to the three partitions of those four branch points
into two pairs. More explicitly, the partition with parts
\(\{a,b\},\{c,d\}\) gives the degree-zero divisor class
\([P_a-P_b]\). It is 2-torsion, is nonzero for distinct branch points,
and equals \([P_c-P_d]\) for the complementary two labels.
The first assertion follows by taking the divisor of
\((T-a)/(T-b)\), and the complementary equality follows from
the divisor of \(Y/((T-b)(T-d))\). This identification survives a
scalar quadratic twist, as the branch labels retain the same
Galois action. The marked-matching stabilizer \(H\) therefore fixes
\(M\); it has order 16, \([M:K]=3\), and \([M:\mathbb Q]=45\).

For a subgroup \(J\le G\), put \(F_J=\Omega^J\) and
\(P_J=\mathbb Z[G/J]\). An orbit incidence map \(A:P_H\to P_J\)
sends \(e_H\) to the sum of an \(H\)-orbit of cosets in \(G/J\).
Equivariance defines every other column. The reverse map
\(B:P_J\to P_H\) is defined by a \(J\)-orbit of cosets in \(G/H\).
The eight pairs of such maps in the certificate involve the
rational field, natural and outer point fields of degree six,
the duad and syntheme fields of degree fifteen, and the field
fixing both a natural and an outer point of degree 36.

We constructed the 45 marked matchings as combinatorial objects
and the six outer points as one-factorizations of the complete
graph on six vertices. For each of the eight stored witnesses the
independent checker identified actual integral incidence maps
achieving its distinguished-column mask, then computed every
column of their composites. It checked
\[
 A_{\mathrm{tot}}=\sum_j B_j A_j=I+2C
 \quad\text{on }P_H
\]
with \(C\) an integral \(G\)-endomorphism. The entries of
\(A_{\mathrm{tot}}\) range from 2 to 11. Each of the five adjacent
transpositions commutes with it, and its integer determinant is
\(-760676451494214707054197788238525390625\).
The identity modulo two already suffices.

## Action on field elements and its domains

Apply \(\operatorname{Hom}_G(-,\Omega^\times)\) to each integral map
before taking squareclasses. Evaluation at \(e_J\) identifies this
group with \(F_J^\times\). In particular the composition reverses
arrows. If an \(H\)-orbit in \(G/J\) is represented by \(gJ\), the
induced map on \(z\in F_J^\times\) is
\[
 A^*(z)=
 \prod_{h\in H/(H\cap gJg^{-1})}h(gz)
 =N_{\Omega^{H\cap gJg^{-1}}/M}(gz).
\]
Here \(gz\) first extends from \(gF_J\) to the intermediate field.
The same formula with the groups interchanged defines \(B^*\).
The identity thus gives, for every \(x\in M^\times\),
\[
 \prod_j A_j^* B_j^*(x)=x\,C^*(x)^2 .
\]
All products and the square on the right live in \(M^\times\).
Working instead in the squareclasses of the splitting field and
taking fixed classes would lose information whenever a nonsquare
in a subfield becomes square in the splitting field.

Fix a common finite rational prime set \(S_0\) and take **all**
places above it in each field; the ordinary \(S\)-class convention
includes all archimedean places. Let \(V_J=F_J(S,2)\) consist of
squareclasses whose valuations outside these finite places are even.
In any tower, extension multiplies local valuations by ramification
indices and norm sums them with residue-degree weights. Thus external
even valuations remain even and external zero valuations remain
zero, including at ramified primes. Conjugation respects this choice
of places. These facts prove that every map restricts to \(V_J\)
and also separately to the \(S\)-unit group \(U_J\). Any integral
\(G\)-map, such as \(C\), is an integer combination of orbital maps,
since the image of a distinguished basis vector has constant
coefficient on each stabilizer orbit. Consequently its induced map
also preserves units and admissible valuations.

Modulo squares we therefore have
\[
 I_{V_H}=\sum_j A_j^*B_j^* .
\]
It follows that the images \(A_j^*(V_{J_j})\) span all of \(V_H\).
Equivalently the product map \((B_j^*)_j\) embeds \(V_H\) in the
direct sum of those auxiliary spaces with left inverse
\(\sum_jA_j^*\). An \(S\)-unit which is a square of an ordinary field
element is already a square of an \(S\)-unit by valuation parity.
The same identity consequently generates \(U_H/U_H^2\) from
the corresponding auxiliary unit squareclasses.

## The \(S\)-class group and permissible shortcuts

There is a natural exact sequence
\[
 0\longrightarrow U_J/U_J^2\longrightarrow V_J
 \xrightarrow{\partial_J}\operatorname{Cl}_S(F_J)[2]
 \longrightarrow0.
\]
For a representative \(z\), halve its principal divisor outside \(S\)
and take that divisor's class. A different representative changes the
halved divisor by a principal divisor. Conversely a divisor class
killed by two yields the required element, and a trivial class
allows a square to be removed to obtain an \(S\)-unit. The boundary
commutes with extension, conjugation and norm by their divisor
formulas. Passing the verified identity to these quotients gives
\[
 I_{\operatorname{Cl}_S(M)[2]}=\sum_j A_j^*B_j^* .
\]
In particular all the target 2-torsion is generated by transfers
from the auxiliary 2-torsion. If each auxiliary group has odd
\(S\)-class order, then the target 2-torsion vanishes. More generally
one may prove that the transfers of nontrivial auxiliary
2-torsion vanish in the target. If a nonzero image occurs, its
lifts in \(V_J\) are needed in addition to units in a spanning
construction. Having an apparent basis of units in every auxiliary
field alone says nothing about these omitted classes.

For an ordinary auxiliary class group let
\(A=\bigoplus_i\mathbb Z/d_i\mathbb Z\) be a provisional PARI BNF
presentation with representing ideals \(\mathfrak g_i\).
A successful \(\mathtt{bnfcertify(bnf,1)}=1\) certifies a
surjection from this presented group to the true class group.
It does not certify a complete unit basis. Suppose that for enough
primes \(\mathfrak q\) over \(S_0\) one verifies the actual fractional
ideal equalities
\[
 \mathfrak q=(a_{\mathfrak q})\prod_i
               \mathfrak g_i^{v_{i,\mathfrak q}} .
\]
Then \(A/\langle v_{\mathfrak q}\rangle\) surjects onto the true
\(S\)-class group, since all \(\mathfrak q\) become trivial there.
The matrix of columns \([\operatorname{diag}(d_i)\mid
(v_{i,\mathfrak q})]\) having full row rank modulo two is sufficient
for this quotient to have odd order. This gives a route to an
unconditional parity certificate with exact ideal HNF checks and
without assuming provisional class orders or units are exact.
If the whole provisional class number is odd, the quotient
certification alone suffices. A provisional odd \(S\)-class figure
without the underlying generation certificate or equivalent proof
does not suffice. PARI documents the quotient-only flag and its
bounded-prime generation check in its official reference.

- [PARI/GP, general number fields, bnfcertify](https://pari.math.u-bordeaux.fr/dochtml/html-stable/General_number_fields.html#bnfcertify)
- [PARI library documentation, bnftestprimes](https://pari.math.u-bordeaux.fr/dochtml/html-stable/usersch6.html)

After \(\mathrm{Cl}_S(M)[2]=0\) is proved, the certified signature
\((9,18)\) gives
\(\dim M(S,2)=27+\#S_{M,\mathrm{finite}}\) by Dirichlet's theorem.
One can then use that many independently separated explicit
squareclasses with verified outside-even valuations, whether or
not their discovery used a provisional unit group. If class
2-torsion survives, add its dimension to that formula. The analogous
formula holds in every auxiliary field.

## Applicability to the eventual elliptic descent

For the two existing twists \(S_0=\{2,3,5,509\}\) is sufficient
for a good-reduction argument away from \(S_0\). There the monic
sextic \(H(T)\) has unit discriminant. Its monic integral quartic
factor \(V(T)\) therefore has unit discriminant. The twist parameters
admit \(S\)-unit representatives in the pair field \(K\), being pair
norms of the genuine \(S\)-units used in the preceding certificate.
At odd residual characteristic the equation \(Y^2=V(T)/\delta\)
has a smooth proper model: the finite chart is smooth by separability,
and in the infinite chart \(Z=Y/T^2\) has nonzero residue at both
geometric points at infinity. The global control point identifies
the curve with its Jacobian, which has good reduction there.
Replacing \(\delta\) by the convenient square-equivalent evaluation
\(Q_{\mathrm{pair}}(\pm18)\) preserves the conclusion.

The true norm \(M(S,2)\to K(S,2)\) is surjective because the
extension has odd degree three and a scalar from \(K\) has norm its
cube. Its kernel is the ambient global space for the cubic Kummer
descent; the established orbital identity is only a means of constructing
the domain and associated class-group information. Exact Selmer
dimensions require the actual norm and the local Kummer images,
including at real places of \(K\) and above two. Group-theoretic rank,
unconditional class and unit data, and exact arithmetic maps for
the abstract auxiliaries remain separate requirements. In particular
no numerical Mordell–Weil rank for either ratio-two elliptic curve
follows from this review.

## Replay

Run from this directory with the original relative lane layout.

    python3 orbits.py | cmp - orbits.json

The checker uses the Python standard library. The receipt records
the full integer matrix hash, the determinant and the witness choices.
