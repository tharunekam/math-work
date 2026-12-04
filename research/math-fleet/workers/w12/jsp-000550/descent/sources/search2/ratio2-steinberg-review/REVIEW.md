# Independent audit of the remaining ratio-two class component

Let \(F\) be the degree-45 marked-matching field, \(J\) the degree-36
field fixing a natural and outer point, and \(K\) the degree-15
pair field. The residual projector \(e\) gives an isomorphism between
the projected squareclass spaces of \(F\) and \(J\). The projected
\(S\)-unit space of each has dimension 19. The fine quadratic
characters of \(F\) are exactly the image of the projected fine
characters of \(J\), and this space embeds in both elliptic
2-Selmer groups over \(K\). Its dimension has not been determined.
These conclusions leave the global Mordell–Weil rank bounds open.

## Verification on the permutation lattices

Write \(\pi_F,\pi_K,\pi_M\) for the permutation characters on the
45 marked matchings, 15 duads and 15 unmarked matchings of six
objects. On all 720 permutations the independent checker computes
\(\chi=\pi_F-\pi_K-\pi_M+1\). Its values are 16 at the identity,
1 on 144 elements, \(-2\) on 80 and zero on 495. Its squared norm
is one and its degree positive. As an integral virtual character it
is therefore irreducible. Over \(\mathbb Z_{(2)}\) its central
idempotent is \(e=(1/45)\sum_g\chi(g)g\), since \(16/720=1/45\)
and \(\chi(g)=\chi(g^{-1})\). The reduction modulo two consists
of all 144 five-cycles. The checker also multiplies this element
by itself in the entire binary group algebra to verify idempotence.

Using explicit permutations of combinatorial objects we build both
incidence maps, insert their central projectors, and verify all columns
of \(BA=e_F\) and \(AB=e_J\) modulo two. On each permutation module
the central projector has rank 16. The seven smaller-field
correspondences sum to \(1-e_F\) on all 45 columns. Finally, \(e\)
is zero on both degree-15 permutation modules. The rank 16 here
belongs to permutation lattices. It is not the dimension of the
projected units or of the class group.

For \(P_H=\mathbb Z[G/H]\) take
\(\operatorname{Hom}_G(P_H,\Omega^\times)= (\Omega^H)^\times\)
before passing to squareclasses. A binary orbital incidence map
has an integral lift. Its induced field map is the product of
the conjugates in the chosen orbit, equivalently extension followed
by norm through the corresponding subgroup intersection. The maps
reverse orientation under this construction. An identity modulo
two lifts to an integer difference \(2C\) with \(C\) equivariant,
which acts by a square in the target field. The same arguments
apply upon restricting to the units and the classes with even
valuation off common \(S=\{2,3,5,509\}\). Thus the two *projected*
subspaces of each such functor really are mutually isomorphic.
The identity does not transport every class in the degree-36 field.

Because the relative norm \(F/K\) comes from an equivariant
correspondence and commutes with the central projector, the **whole**
projected global squareclass space \(eF(S,2)\) is in that norm's
kernel. The corresponding projector is zero on \(K\). This by
itself gives no local Kummer condition at the bad places for
arbitrary projected classes.

## The projected \(S\)-unit rank

Over \(\mathbb Q\) the \(S\)-unit representation in the splitting
field is the augmentation hyperplane in the rational permutation
module on the places over \(S\) and infinity. This follows from
the \(S\)-unit theorem and the equivariant logarithm map over the
reals; the real character also gives its rational multiplicities.
For each rational place \(v\), Frobenius reciprocity gives the
multiplicity of \(\chi\) contributed there as
\(\dim\chi^{D_v}\), for decomposition subgroup \(D_v\).
The augmentation removes only a trivial character. The equality
\(\chi=\pi_F-\pi_K-\pi_M+1\) evaluates this multiplicity by
counting the primes or archimedean places in each field. Each of
the two subgroups defining \(F,J\) has a one-dimensional
\(\chi\)-invariant space: its multiplicity times the ordinary
degree 16 is the rank of the projected permutation lattice. A
\(\mathbb Z_{(2)}\)-idempotent splits the localized lattice, so its
rank survives reduction modulo two.

We independently factored the exact field polynomials over
\(\mathbb Q_p\) at all four rational primes and used the real-root
counts at infinity.

| Places | Marked matching \(F\) | Pair \(K\) | Matching \(M\) | Contribution |
|---|---:|---:|---:|---:|
| Infinite | 27 | 9 | 11 | 8 |
| Above 2 | 4 | 2 | 3 | 0 |
| Above 3 | 27 | 11 | 9 | 8 |
| Above 5 | 4 | 2 | 2 | 1 |
| Above 509 | 9 | 4 | 4 | 2 |

The total is 19. One may equally take fixed \(S\)-units first and
then rationalize; invariant \(S\)-units of the splitting field
are the \(S\)-units of the fixed field. The only 2-primary torsion
in \(U_F\) and \(U_J\) is \(\{\pm1\}\): \(F\) is real at some
places, and \(J\) has no quadratic subfield containing \(i\) since
its stabilizer contains odd permutations and \(A_6\) is the unique
index-two subgroup of \(S_6\). The projector kills trivial torsion.
Consequently the projected \(S\)-unit squareclass dimension is
exactly 19.

## Ideal classes, their dual and the Selmer injection

Let \(D_L\) consist of those \([a]\in L^\times/L^{\times2}\) for
which \(L(\sqrt a)/L\) is unramified at every finite place, split
at every finite place in \(S_L\), and split at all real places.
By ordinary class field theory and quadratic Kummer theory this
is canonically \(\operatorname{Hom}(\mathrm{Cl}_S(L),\mathbb F_2)\).
Its dimension equals the dimension of \(\mathrm{Cl}_S(L)[2]\).
The two spaces have different canonical meanings. In particular
\(D_L\) is not the group of squareclasses obtained by selecting
arbitrary principal generators of squares of 2-torsion ideals.

Extension, conjugation and norm preserve \(D_L\) for all fields
in question. At \(S\) and real places the components are squares
and the products remain squares. Outside \(S\) the residue
characteristic is odd, and being locally unramified means the
valuation is even; extension multiplies it by the ramification
index and norm adds it with residue-degree weights. The seven
smaller-field maps for \(1-e_F\) factor through fields with
trivial \(D\). The rational and natural fields have trivial
ordinary class group; both degree-15 fields have odd class number
by the separate Brauer certificate. For the outer sextic we
independently verified the conditional degree-two advantage:
the class generation certificate is unconditional, and the exact
nine \(S\)-prime HNF relations have exponent parities
\(1,1,0,0,0,0,0,1,1\) on its sole class generator. Hence its
\(S\)-class group is trivial as well.

Accordingly \(D_F=e_FD_F\simeq e_JD_J\). In the natural exact
sequence
\[
 0\longrightarrow U_F/U_F^2\longrightarrow F(S,2)
 \longrightarrow\mathrm{Cl}_S(F)[2]\longrightarrow0
\]
the idempotent is also exact. By the same small-field argument
the entire last term is projected. Thus
\(\dim e_F F(S,2)=19+\dim D_F\), with the equality of the last
dimensions following from finite abelian group theory. This
numeric equality is not a canonical identification of the two
class-group functors.

The étale cubic Kummer algebra for both curves is \(F/K\).
Its norm on \(D_F\) lands in \(D_K=0\). The split sequence for
cubic descent therefore embeds each element into \(H^1(K,E[2])\)
as a norm-kernel squareclass. At every finite place in \(S_K\)
and every real place it restricts to zero. At other finite places
the curve has good reduction and the residue characteristic is
odd. There its local Kummer image is all of \(H^1_{\rm unr}(K_v,E[2])\):
doubling is invertible on the formal kernel and Lang's theorem
identifies the reduction Kummer image with \(H^1(k_v,E[2])\).
The cubic components are unramified there and the local value of
the class is unramified in each, so the split cubic sequence puts
it in that local image. This proves the claimed injection into
each Selmer group. Neither its image in the Tate–Shafarevich group
nor its intersection with the known global points has been computed.
The 19 projected unit classes do not automatically satisfy these local
conditions.

## Replay

    python3 verify.py --gp /path/to/gp | cmp - verify.json

The independent program uses the Python standard library and
PARI/GP 2.17.2. The receipt pins the combinatorial and field inputs.
