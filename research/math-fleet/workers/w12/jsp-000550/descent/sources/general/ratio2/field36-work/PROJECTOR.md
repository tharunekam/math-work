# The remaining degree-sixteen component of the ratio-two descent

Let Ω be the splitting field of the ordinary sextic from the ratio-two length-five case. Write G = S₆. Write M for the degree-45 marked-matching field, K and K′ for the degree-15 pair and matching fields, and F for the degree-36 field obtained by adjoining one natural and one outer root. The finite rational set S consists of 2, 3, 5 and 509. For each field L we take all primes above S. Write L(S,2) for global squareclasses with even valuations elsewhere.

## A simultaneous projector on the two fields

For the permutation character π of a transitive orbit use the field degree as its subscript. The two degree-15 orbits are distinguished by their underlying objects. Put

    χ = π₄₅ − πpair − πmatching + 1.

Counting all 720 elements gives character values 16 once, −2 eighty times, 1 one hundred forty-four times and 0 four hundred ninety-five times. This virtual character has positive degree and inner product one with itself, so is irreducible. Its central idempotent in the 2-adic group ring is

    e = (1/45) Σg χ(g)g.

The character is real and invariant under inversion. Modulo two this is the sum over the 144 five-cycles. The explicit permutation-matrix calculations in character.py give rank 16 on both the 45- and 36-point orbits. Seven integral compositions of orbital maps through the fields of degrees 1, 6, 6, 15 and 15 yield 1−e on the first module modulo two. A projected orbital map between the two modules and another in the reverse direction compose to e on each module. All columns are verified. The multiplicative maps on fields are contravariant under Hom of the permutation lattice into Ω×. An orbital sum sends an element to a product of conjugate elements computed by a relative norm after restriction. An even integral additive discrepancy thus gives a square in the appropriate field. Restriction, conjugation and norm preserve even valuations off S. Consequently these identities act exactly on the squareclass groups.

It follows that the easy fields together with e F(S,2) generate M(S,2). The two e-components are isomorphic. The finite enumeration of correspondences through every subgroup of index at most 30 does not generate the full identity on M. Projecting to the cubic norm kernel alone cannot resolve this failure, since the complementary norm followed by restriction already factors through K.

## The units that must be found

For an ambient splitting field Ω, the rational representation of S-units is the sum of its place permutation representations for the infinite place and S, minus one copy of the trivial character. This follows by taking the logarithmic embedding of ordinary units together with the valuation exact sequence for the S-units. The omitted class and root-of-unity groups are finite. Rational fixed subspaces give the corresponding units in each subfield. Both degree-36 and degree-45 permutation modules contain χ with multiplicity one. Thus the rank of the projected units of either field is the sum of the dimensions of the invariant subspaces of χ under the decomposition groups at these places. For each place this is the difference of the numbers of places on the three permutation orbits plus one.

| Rational place | M, degree 45 | K, pair | K′, matching | χ fixed dimension |
|---|---:|---:|---:|---:|
| Infinity | 27 | 9 | 11 | 8 |
| 2 | 4 | 2 | 3 | 0 |
| 3 | 27 | 11 | 9 | 8 |
| 5 | 4 | 2 | 2 | 1 |
| 509 | 9 | 4 | 4 | 2 |

The 2-integral idempotent splits the finitely generated S-units after tensoring with Z₂. The only 2-power roots of unity in these fields are ±1. The marked field has a real place. The degree-36 field has no quadratic subfield because its stabilizer F₂₀ contains odd permutations. The trivial torsion is annihilated by e. The e-projected S-unit squareclasses therefore have dimension **19**, including eight ordinary-unit directions. These counts are independent of the class groups. A direct source for the counts is unitrank.gp.

## An obstruction that both local Selmer filters retain

Let D(L) denote quadratic Kummer characters unramified at all places, split at all real places and all primes above S. Ordinary global class field theory canonically identifies D(L) with Hom(Cl_S(L), F₂). Restriction, conjugation and norm preserve D. At primes in S and at infinity this follows by taking local squares. At other primes it follows from even valuations in odd residue characteristic. The local conditions on these quadratic characters use the **ordinary** S-class group.

All easy fields have odd S-class group by the separate degree-six and degree-fifteen certificates. The correspondence identities give an isomorphism

    D(M) = e D(M) ≅ e D(F).

Its norm to K belongs to D(K) = 0. For the two elliptic curves the cubic two-division algebra is M/K. The split norm sequence on the three two-division roots identifies the Kummer cohomology with the kernel of norm on squareclasses. Every element of D(M) gives a locally trivial class at the dyadic, bad and real places. At each remaining place it gives an unramified class in the two-torsion cohomology, precisely the local Kummer subgroup at odd good reduction. Indeed multiplication by two is étale at good reduction, and the unramified local subgroup has size equal to that of the local rational two-torsion, also the size of the Kummer image. The curve denominators and discriminants have support in S, as directly evaluated by curve_primes.gp. Therefore D(M) injects into **both** two-Selmer groups. This argument supplies no value for its dimension. A class in this subspace might already come from a rational point or might lie in the Tate–Shafarevich group.

The standard valuation exact sequence has Cl_S(L)[2] as its quotient by S-units, whereas D(L) is the dual of Cl_S(L)/2. Their total dimensions agree. On the e-component the same holds because e is 2-adically integral and self-adjoint under class-field reciprocity, which interchanges norm and restriction. Equivalently apply e to the finite 2-primary class group, on which the dimensions of the kernel and cokernel of multiplication by two are equal. The remaining squareclass dimension on F is therefore 19 + dim eD(F). Certifying oddness of the entire degree-36 class group is sufficient. Certifying this single class-group component and furnishing its 19 projected units suffices as well. Determining the elliptic ranks still requires the norm and local Kummer computations on the resulting global group.

## Analytic size

The same character calculation gives π₃₆ = π₆ + πouter6 − 1 + sign·(π₁₀−1) + χ, where the degree-ten field parametrizes partitions into two triples. The degree-20 field obtained by adjoining the sign quadratic to that field has character π₁₀ + sign·π₁₀. Consequently the Artin factor for χ remains after accounting for these smaller-field zeta functions. The conductor-discriminant formula gives conductor 2²⁶·5¹⁸·509⁸. Its square root is 1,073,967,432,976,000,000,000. conductor.gp verifies the auxiliary degree-20 discriminant. This is a size indicator for direct analytic computation and provides no estimate of the class-group component.

The algebraic inputs for M and F and the earlier transfer verification are in the parent's ratio2 manifest. The field-theoretic sources are [Milne, Class Field Theory](https://www.jmilne.org/math/CourseNotes/cft.html), [Schaefer, 2-descent on the Jacobians of hyperelliptic curves](https://doi.org/10.1006/jnth.1995.1044) and [Biasse, Fieker, Hofmann and Page, Norm relations and computational problems in number fields](https://arxiv.org/abs/2002.12332).
