# Finite second covers for the ratio-two direction

The normalized elliptic half Q of a genuine rational direction has no Steinberg component, by the diagonal-cover proof in the adjacent field36-work packet. Its elliptic Kummer class therefore has the form V(u) for a unique class u of the matching field J satisfying the rational square-norm condition. Here V restricts u to the marked-matching field M, then divides it by the restriction of its norm to the pair field K. All fields and curves are those of the ratio-two manifest.

## Complete global classes and local elliptic restrictions

The separately established odd S-class number of J and the S-unit theorem give dim J(S,2)=29. global.gp proves support in S by exact principal ideal equalities for every one of 29 candidates. A nonsingular 29-character matrix proves independence. The norm to Q has rank five, leaving 24 columns. The sum of the two small roots' product and the quartic resolvent root generates the appropriate matching subfield of M. Its defining polynomial and both relative and absolute embeddings are checked. Each V-column has square relative norm.

At a finite place v of K, let w run over the factors of M above v. The standard elliptic Kummer coordinate X minus the cubic root has local target E(Kᵥ)/2 of dimension number(w)−1 plus [Kᵥ:Q₂] at a dyadic place. This follows from the norm-split two-torsion representation and the structure of the local elliptic group. For the local squareclasses in each factor the verifier takes valuation parity plus either the odd-residue unit character or the even-order cyclic coordinates of the unit group modulo the uniformizer to the power 2e+1 at two. It checks the local square root condition for every abscissa witness, including near a rational torsion branch at the ramified place over five.

The deterministic verifier reaches exactly the target dimension at all 19 finite places of K for each of the two twists. Its orthogonal tests leave dimensions 5 and 7 at indices 4 and 7. The real norm-kernel condition requires that the coefficient at the smallest of the three cubic roots be positive at each real pair embedding. real.gp distinguishes these roots using strict rational separators and exact algebraic signs. These tests preserve dimensions 5 and 7. In particular these are the dimensions of the contribution to the elliptic two-Selmer groups in the **specified matching summand**. They are not dimensions of the unrestricted Selmer groups.

## The nine geometric pullbacks

Let the six outer objects be the pentads. A matching lies in exactly two pentads, so the 15 matchings are edges of a second complete graph on six vertices. After undoing V, the rows of the geometric Kummer calculation on the true half span exactly the nine-dimensional space of even-cardinality cycles in the outer graph. outer_degree_test.py checks this on the 192 loop generators. In particular every vertex has even degree.

For a global squareclass u this forces the product of its edge conjugates incident to a fixed outer vertex to be a square in the outer sextic field O. To see the arithmetic implication, view all the elliptic two-torsions as one permutation-equivariant finite group scheme over Q. Its Kummer torsor pulls back along the normalized map from the diagonal curve. The outer incidence homomorphism kills each geometric monodromy row. The pushed-forward torsor is therefore constant, and its value at the rational base is trivial. Under the Kummer identification, its six components are the five-edge products.

The precise target is the augmentation of the six-vertex module. The square root s of the product in O must additionally satisfy Norm(s)=Norm(u). Indeed chosen edge square roots induce vertex square roots by multiplying on their incident edges. Multiplying over the six vertices gives Norm(u), since every edge occurs twice. The difference from the globally equivariant vertex square roots given by s is an even sign vector exactly when this displayed norm identity holds. Since the outer field has even degree, the sign does not depend on the choice of s.

outer_transfer.gp realizes this product by adjoining a second, distinct outer root and taking the degree-five norm. The unique isomorphism between J and the unordered pair-sum field of the outer sextic is checked, as is the defining polynomial after substitution in the degree-five algebra. Eight independent residue conditions reduce the two spaces to dimensions 4 and 6. On every surviving basis vector orient.gp finds an exact square root and verifies the norm orientation. There are consequently 16 and 64 candidates for a true direction at this stage.

## Reduction at good primes

For each rational prime from 7 through 199, the rational projective direction t must have the required common root-field squareclass over the residue fields, away from any branch coordinate that vanishes. A common scalar nonsquare can change the residue character only in odd residue degrees. A finite t must also admit some reduced lower center x satisfying

    (t⁵−2)x⁴−5(t³−2)x²+4(t−2)=0.

The infinite direction is retained. At every degree-one pair embedding, the code enumerates the reduced elliptic group and takes the Kummer characters of each possible Q, including the derivative value at two-torsion. Doubling Q and evaluating both points over the same quartic abscissa gives its set of possible rational directions. The opposite base and quartic infinities are handled separately. The same t must work at every inspected embedding. For higher-degree local components containing a rational cubic root, high.gp performs this test for that root independently whenever the residue-field cardinality is at most 4,200. The number of elliptic points enumerated is checked against the finite-field curve cardinality. Treating roots separately only weakens the restriction.

These necessary conditions leave **eight** masks for twist 4 and **48** masks for twist 7. The reductions are strict at primes 17 and 53. good_sieve.json includes each discarded mask and the remaining masks. A surviving cover has passed these tests. Its rational-point set has not been determined. An independent global Kummer evaluation identifies the six known nonbase normalized halves. The code verifies each applicable known direction against its local mask at every tested prime; in particular the actual overlap mask 13975888 remains at direction 8/7 everywhere. The overlapping equal-LCM solution with centers 7 and 8 prevents a contradiction based solely on finite local conditions that accept that solution.

## Reproduction

Use the checked PARI 2.17.2 runtime with a 750 MB stack. Set the working directory to general and load ratio2/classes.gp, ratio2/pair.gp, ratio2/shared45.gp and ratio2/outer_fields.gp before matching-descent/global.gp. The three subsequent arithmetic tests are independent.

* Load odd_witnesses.gp, dyadic_witnesses.gp and replay.gp for the deterministic finite-place proof. Every stored abscissa is tested.
* Load real.gp for the real-place test. Load outer_transfer.gp for the outer incidence test. Run python3 combine.py next in matching-descent, then load outer_transfer.gp, combined.gp and orient.gp after the global inputs to check exact square and orientation.
* Load good.gp for degree-one good-reduction data. Load good_dirs.gp and high.gp for the additional higher residue degrees. Run python3 good_sieve.py in matching-descent. The rational-direction list in good_dirs.gp is obtained from good.txt and the displayed center equation; the final sieve independently intersects with that equation.

No arithmetic of an uncertified degree-36 class group is used.
