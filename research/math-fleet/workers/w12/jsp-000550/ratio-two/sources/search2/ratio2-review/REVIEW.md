# Independent review of the length-five ratio-two covering classes

Every disjoint length-five LCM collision with product ratio two must
lie on one of two explicit pair-field twists. Their indices are 4
and 7 in the producer's ordering, corresponding to root-field masks
18 and 30. The sixteen preliminary indices specify sixteen distinct
squareclasses in the pair field. The two remaining twists have
rational-direction controls, including the overlapping centers
\(7,8\) on twist 7. Classification of the relevant points on either
twist remains open.

## The homogeneous root class

Write \(F(z)=z(z^2-1)(z^2-4)\). For positive centers \(x,y\ge3\),
\(t=y/x\) and \(F(y)=2F(x)\) give
\[
 (t^5-2)x^4-5(t^3-2)x^2+4(t-2)=0.
\]
The discriminant \(D(t)=9t^6+32t^5-100t^3+32t+36\) is a rational
square because \(x^2\) is a rational root. Set \(T=9t=v/w\) in
coprime integers and \(H(T)=9^5D(T/9)\). This monic polynomial
is the minimal polynomial of an integral element \(\theta\) of
\(N=\mathbb Q(u)\), where \(u^6+10u^4-10u^3+4u+10=0\).
We checked the exact embedding in both power bases. Thus
\[
 N_{N/\mathbb Q}(v-w\theta)=w^6H(v/w)
\]
is a nonzero square. Both \(w^6\) and \(9^5\) are squares. A finite
rational direction cannot be a root of the irreducible sextic.

Let \(S=\{2,3,5,509\}\). Both the monic polynomial discriminant and
the field discriminant have all their prime factors in \(S\). For
\(\ell\notin S\) dividing \(w\), \(v-w\theta\) is a unit at every
place above \(\ell\). Otherwise \(v/w\) has a residue, and a prime
dividing \(v-w\theta\) must correspond to the linear factor
\(T-v/w\bmod\ell\). Separability and the unramified maximal order
at \(\ell\) give at most one such prime, of residue degree one.
Its valuation therefore equals the even valuation of the rational
norm. Thus \([v-w\theta]\) belongs to \(N(S,2)\), the squareclasses
with even valuations outside \(S\). The primitive homogeneous
coordinate at infinity also gives a rational class, though the
positive-center application has finite \(t\).

The independent number-field certificate gives field discriminant
\(-407200000\), signature \((0,3)\), class number one, and ten primes
in \(S_N\). PARI's \(\mathtt{bnfcertify}\) returns one. Hence the
global \(S\)-unit squareclasses span \(N(S,2)\) and have dimension
\(3+10=13\). The rational norm is positive in a totally complex
field. On the displayed basis its four valuation rows at \(2,3,5,509\)
have binary masks \(1,30,192,256\) and rank four. Rational norm square
therefore cuts the dimension to nine. We independently recovered
the five rational classes \(-1,2,3,5,509\) in the displayed basis
using valuations and nonsquare residue tests. Their masks are
\(4096,2048,6206,5312,7680\), independent of one another. Each
lands in the norm kernel since the extension degree is six. Their
quotient leaves four generators, with masks \(6,10,18,192\).

## Passage to the degree-15 pair field

The good-prime factorization types at \(7,13,71\) are respectively
\(6\), \(1+5\), and \(1+2+3\). They give a transitive Galois group
whose root stabilizer is transitive on the other five roots, and a
permutation whose cube is a transposition. Double transitivity
then gives every transposition, so the group is \(S_6\). For two
distinct roots \(\theta_1,\theta_2\), the fields
\(M=\mathbb Q(\theta_1,\theta_2)\) and
\(K=\mathbb Q(\theta_1+\theta_2,\theta_1\theta_2)\) have degrees
30 and 15. Their stabilizers fix respectively an ordered pair
and the underlying unordered pair. The nontrivial automorphism
of \(M/K\) exchanges the two roots.

Embed \(N\) by \(\theta\mapsto\theta_1\).
The pair norm of \(v-w\theta\) is the product of the two linear
factors. Multiplication by a rational scalar changes this norm by
a square in \(K\); changing the root-field representative by a
square has the same effect. Write \(Q(T)\) for the monic pair factor
and \(V(T)=H(T)/Q(T)\) for its quartic complement. For any admitted
direction, \(Q(T)\) and \(V(T)\) have the same squareclass in \(K\)
since their product is a rational square. The factors of \(w^2,w^4\)
in passing to the homogeneous forms preserve these classes. Their
common class is therefore one of the sixteen computed pair norms.

There is no further identification of these sixteen classes in \(K\).
At a good prime \(p\) and distinct simple residues \(r,s\) of the
reduced defining polynomial of \(u\), take the two embeddings of
\(N\) into \(\mathbb Q_p\) determined by Hensel lifts of \(r,s\).
They extend jointly to \(M\) because every ordered pair of distinct
conjugates is conjugate under \(S_6\). An image in \(K\) of the pair
norm of \(b\) has residue \(b(r)b(s)\). For the following rows every
basis element has unit rational denominator and nonzero residue
at both roots. Thus the Legendre symbols of these products give
actual squareclass characters on the generated subgroup.

| \(p\) | \(r\) | \(s\) | Character mask on the four quotient generators |
|---:|---:|---:|---:|
| 17 | 5 | 15 | 6 |
| 53 | 4 | 17 | 2 |
| 61 | 13 | 37 | 9 |
| 151 | 59 | 137 | 8 |

The four rows have rank four. This verifies that the preliminary
collection really has sixteen distinct pair-norm squareclasses.

## Necessary local conditions and their precision

Use both projective charts for \(t=y/x\) over \(\mathbb Q_p\). Write
\((x,y)=g(a,b)\), with \((a,b)=(1,t)\) for an integral affine
coordinate, or \((a,b)=(t,1)\) with the inverse coordinate \(t\)
divisible by \(p\). Then \(g\) is the corresponding unnormalized
integer center. In the affine chart a representative of the root
factor \(v-w\theta\) is \(9t-\theta\) up to a rational local scalar;
in the inverse chart such a representative is \(9-t\theta\).
These statements do not require \(T=9y/x\) to have a prescribed
denominator at \(3\). We allow all rational local scalar squareclasses
when testing a proposed global class.

Every residue of \(g\bmod p^h\) is included. The scale equation is
\((F(gb)-2F(ga))/g=0\) evaluated as a polynomial in \(g\); at \(g=0\)
its constant term is \(4(b-2a)\). Division is valid for the actual
positive center, also when its residue vanishes. For a length-five
interval the excess of the product's \(p\)-valuation over its
LCM's valuation is
\[
 \sum_{j\ge1}\max(0,\#\{i\in[-2,2]\mid p^j\mid x+i\}-1).
\]
Powers larger than four have at most one multiple in the interval
and contribute zero. Our independent scale scan evaluates these
counts on all residues. Equal LCMs and product ratio two require
the right center's excess minus the left center's excess to equal
one at 2 and zero at 3.

For a root-field place \(\mathfrak p\) above \(p\) with ramification
index \(e\), write \(z\) for a reference linear factor in a local
direction cell. Its variation has valuation at least
\(eh+v_{\mathfrak p}(9)\) in the affine chart or
\(eh+v_{\mathfrak p}(\theta)\) in the inverse chart. If this lower
bound strictly exceeds \(v_{\mathfrak p}(z)+2v_{\mathfrak p}(2)\),
Hensel's lemma makes \(z\)'s squareclass constant throughout the
cell. At each such stable place we directly test every candidate
against each rational scalar. The same scalar is required at all
the stable places above that rational prime. At 2 the unit test
uses the full local unit group modulo \(\mathfrak p^{2e+1}\), checking
logarithm parity in each cyclic factor of even order. At 3 it uses
quadratic residuosity of the normalized unit. Odd valuation excludes
a square at either prime.

Every cell is retained for testing. An unresolved place imposes
no constraint within its cell. Specifically the affine cells
\(t\equiv13,25\bmod81\) have four stable places out of five. Both
cells survive the four valid tests with class index 4. No rejection
uses loss of precision.

| Prime | Modulus | Directions passing the scale and defect test | Admitted indices |
|---:|---:|---:|---|
| 2 | 128 | 64 | 0, 3, 4, 7 |
| 3 | 81 | 36 | 4, 7, 8, 12 |

Intersecting leaves indices 4 and 7. Exact root-field square roots
were obtained and verified for seven controls. The direction \(8/7\)
has index 7, with interval products 15,120 and 30,240 and common
LCM 2,520. Its centers differ by one. The grid directions
\(-2,-1/2\) have index 4. These controls attest to the coverings'
squareclasses. They do not produce a disjoint positive solution or
decide existence on either twist in the required range.

## Reproduction

From this directory, with PARI 2.17.2 installed, run

    python3 field.py --gp /path/to/gp | cmp - field.json
    python3 local.py --gp /path/to/gp | cmp - local.json
    python3 controls.py --gp /path/to/gp | cmp - controls.json

The field reconstruction certifies its own number field and its
global \(S\)-units. The local reconstruction reads the frozen field
polynomials and uses number-field operations only. The producer
transcripts are used for comparison with the reconstructed masks
and to identify the seven controls to test.
