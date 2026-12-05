# The exact weight-four count for the binary two-zero code with checks 3 and 7

For Q=2^m let A4 be the number of four-element sets of nonzero elements of F_Q whose cubes and seventh powers both sum to zero. For a polynomial L(T) with constant term one write S_m(L) for the coefficient of T^m in T L'(T)/L(T). The following integer formula applies for every m≥1. Its proof uses a regular degree-24 cover of the projective line.

| Representation | Dimension | L(T) in ascending coefficient order |
|---|---:|---|
| sign | 1 | 1,0,2,2,4,0,8 |
| standard | 3 | 1,0,1,0,2,0,8 |
| signed standard | 3 | 1,−1,1,−1,0,−2,6,−8,12,−8,0,−16,32,−64,128 |
| pair partitions | 2 | 1,0,−1,2,−2,0,8 |

Set N_m=Q+1+Σ dim(χ) S_m(L_χ). Then

    24 A4 = (Q−1) (N_m − 14 [2|m] − 48 [6|m]).

In particular A4 vanishes exactly when m∈{1,2,4,5}. For the admissible fields with 7 invertible modulo Q−1, the map x↦x^(3/7), taking 0↦0, is APN exactly in these four degrees. The APN and code claims concern one fixed rational exponent and its two checks. They do not determine the enumeration of all four-uniform permutation classes.

## A normalized quartic

Four distinct points with vanishing first and third power sums cannot occur in characteristic two. Writing the points as x,x+t,y,y+t with t≠0, equality of the two cubic differences forces (x+y)(x+y+t)=0. Thus each four-element set counted by A4 has a unique scalar multiple whose first power sum is one. Put s=e₂ and write e_i for the elementary symmetric functions. Newton's identities give e₃=1+s from p₃=0 and s²+s e₄+s+1=0 from p₇=0. In particular s≠0. The four positions are the roots of

    F_s(X)=X⁴+X³+sX²+(1+s)X+s+1+s⁻¹.

The scaling orbit has length Q−1, since its normalized first sum is 1. A parameter with e₄=0 satisfies s²+s+1=0. At each of these two parameters the nonzero cubic factor has no root in F₄ (direct substitution of 0,1,s,s+1) and splits in F_(2^6). Hence exactly 2[6|m] fully split parameters contain a zero coordinate. Those parameters also give exactly 2(Q−1)[6|m] weight-three words by adjoining a zero coordinate. Weight one or two cannot occur, by coprimality of 3 and 7.

## The splitting curve and both ramified fibres

Write C for the smooth projective curve of the geometric splitting field of F_s over F₂(s). The quartic sheet model is the double cover of the X-line

    C₀ s²+C₀(X+1)²s+1=0,     C₀=X²+X+1.

The Artin–Schreier coordinate s/(X+1)² has right hand side 1/(C₀(X+1)⁴). Its two simple poles lie at the roots of C₀. At X=1, writing z=X+1, the Laurent expansion starts z⁻⁴+z⁻³; reduction of z⁻⁴ leaves a pole of odd order 3. The Artin–Schreier genus formula gives sheet genus three and geometric irreducibility. The extension over the s-line has degree four. Generically F'_s=X²+1+s, and at its unique critical root the quartic value is 1/s. Thus ramification occurs only over 0 and infinity.

At s=0 the sole preimage has X=∞ and z=1/X is a uniformizer on this branch. In fact s=z⁴+z⁵+O(z⁶) by the displayed equation; the other branch at X=∞ goes to s=∞. The local sheet has ramification index and different exponent four. If I is its geometric Galois inertia and P its wild subgroup, then P is transitive on four sheets: the number of its orbits divides both four and the odd integer |I/P|. The permutation conductor is at least 3+3/|I/P|, since I₀ and I₁ are both transitive. The only odd possibilities for the tame quotient in S₄ are one and three. Hence the tame index is three. Its wild Sylow is normal and transitive, so I=A₄ and P=V₄; equality in the conductor bound forces I₂=1. At infinity the quartic has two unramified finite branches at the two roots of C₀ and one sheet branch of index two at X=∞. Riemann–Hurwitz for the genus-three degree-four sheet leaves different 8 at this last point, hence its quadratic inertia has lower jump 7. The arithmetic and geometric groups both equal S₄, since A₄ and a transposition already generate S₄. In particular C is geometrically integral over F₂.

In the normal closure, the degree-12 inertia at zero has different (12−1)+(4−1)=14. The quadratic inertia at infinity has different eight. Riemann–Hurwitz gives 2g(C)−2=−48+2·14+12·8=76. Above zero the binary Frobenius inverts tame inertia modulo V₄, which acts nontrivially on the two cosets of A₄. Both places thus have residue degree two. Above infinity Frobenius exchanges the two unramified F₄ labels; its residue coset modulo the transposition inertia also has order two. All twelve points there have residue degree two. Together the branch contribution is 14[2|m]; each split unramified quartic gives 24 rational points. Removing the two possible zero-coordinate parameters gives the formula.

## Computing and certifying the Artin factors

Use the conjugacy classes (identity, transposition, double transposition, 3-cycle, 4-cycle). The four character rows are respectively (1,−1,1,1,−1), (3,1,−1,0,−1), (3,−1,−1,0,1), (2,0,2,−1,0). In the regular representation the multiplicities are their dimensions. For these nontrivial irreducibles the compact curve Artin numerator is a polynomial; the zero and degree-two cohomology of a geometrically connected regular curve are both trivial representations. The conductor formula for its degree is

    −2dim(χ) + codim V^A₄ + (1/3)codim V^V₄ + 8 codim V^⟨(12)⟩.

This gives 6,6,14,6. After weighting by dimensions the sum is 78, as required by genus 39. For each s≠0 the squarefree quartic's numbers of linear and (when necessary) quadratic roots determine its Frobenius class. Compute the two degrees of gcd(F_s,X^Q−X) and gcd(F_s,X^(Q²)−X). At zero only sign has inertia invariants and that trace is (−1)^m. At infinity the invariants trace is (χ(F)+χ(F(12)))/2 where F is the identity for even m and (34) for odd m. Sum these traces over all points of the s-line to obtain S_m. The coefficient recursion is k l_k=Σ_{i=1}^k l_(k−i) S_i, l₀=1. The degree bounds thus turn exhaustive counts through m=14 into an exact determination for all m. Whole new extension degrees 15, 16 and 17 check every factor separately. The accompanying JavaScript independently constructs the finite fields, factors squarefree quartics and verifies the branch corrections and coefficient recurrences. Run `node artin-counts.js verify 17` to regenerate every table; `node artin-counts.js evaluate 64` returns exact counts without enumerating a finite field.

| m | 7 | 8 | 11 | 12 | 13 | 14 | 15 | 16 | 17 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| A4 | 889 | 1,020 | 157,619 | 663,390 | 2,129,660 | 13,991,082 | 50,166,277 | 185,857,260 | 717,482,654 |

A second exhaustive method forms unordered input pairs, compares their two syndromes and counts coincident pairs directly. It agrees through m=15, including 536,821,761 pairs in that last field. The genus-39 Hasse–Weil bound gives N_m≥Q+1−78√Q>62 for m≥13; the raw table supplies all smaller zero and positive counts. For an admissible denominator, the parity-check matrix parametrizes the graph (t⁷,t³) over t≠0. Absence of triples and quadruples is precisely the APN condition after (0,0) is restored to that graph.

For comparison, Boston and McGuire previously obtained the weight distributions of the (3,5) and (1,11) codes. The consecutive-pair companion derives the (3,5) weight-four term independently. See N. Boston and G. McGuire, *The weight distributions of cyclic codes with two zeros and zeta functions*, J. Symbolic Comput. 45 (2010), 723–733, doi:10.1016/j.jsc.2010.03.007.
