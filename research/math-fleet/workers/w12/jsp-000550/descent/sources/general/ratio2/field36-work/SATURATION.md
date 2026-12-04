# Complete two-saturation of the ratio-two control subgroups

Order each twist's points P₁,…,Pᵣ as in the degree-fifteen control packet. Their original direction order and their enlarged generators are

| Twist | Original directions | Generators of the enlarged subgroup |
|---|---|---|
| 4 | −2, −1/2, −16/5 | P₁, P₂/2, (P₁+P₃)/2 |
| 7 | 2, 1/2, −4, 8/7, −10/13 | P₁, P₂/2, (P₁+P₃)/2, (P₁+P₄)/2, P₅/2 |

Here each division denotes the explicit point recorded in halves.txt. The elliptic two-division cubic is irreducible over the pair field, so there is no rational two-torsion. The division polynomial search in halves.gp verifies the six divisions by exact point equality. The rank lower bounds already proved give the indices of the original subgroups in these enlarged subgroups as 4 and 16.

Both enlarged subgroups are two-saturated in their respective full Mordell–Weil groups. At degree-one good primes, each linear factor of the two-division cubic gives a binary character by taking the quadratic residue symbol of X(P) minus the corresponding root. All selected points have finite coordinates and nonzero difference at the witness primes. The three masks 7, 6, 3 have binary rank three for twist 4. The five masks 15, 28, 1, 13, 23 have binary rank five for twist 7. Consequently every nonzero class modulo twice the enlarged subgroup has nonzero image in the ambient elliptic group modulo twice that group. Any failure of two-saturation would produce an ambient half of such a class, a contradiction.

A Python standard-library verifier recomputes the six exact divisions over the degree-fifteen field by projective cross multiplication and all eight character masks from the recorded affine coordinates. Its only outside input is the frozen algebra.json in the control packet. All successful prime, pair-root and torsion-root witnesses are stored in saturation.json; the primes used are 17, 59, 61 and 79. To reproduce from this directory, run python3 saturation_verify.py and compare its stdout with saturation.json.

This controls subgroup indices at two. The global ranks still have only the established lower bounds 3 and 5. The earlier 701-adic conditional rational-direction theorem already allowed arbitrary subgroup indices coprime to 701.

# Degree-36 arithmetic probe

A 600-second PARI 2.17.2 provisional BNF discovery on the exact degree-36 maximal order completed 116 observed relation insertions; the last small-norm stage still requested 805 relations in 804 ideals. It reached its time limit before returning any BNF. No class group, fundamental units or analytic value was obtained. The source is probe600.gp; discovery-stage receipts include probe600.status and probe600.summary. The bounded sweep of 146,410 differences of small elements of the two sextic fields returned zero nonzero elements with S-smooth norm. Twelve completely split prime samples gave zero projected Steinberg characters on the enlarged generators, leaving the 19-unit target unresolved.

Cyclic prime-degree isogeny descent of small degree is unavailable on these two elliptic curves. At every odd prime degree at most 101, isogeny.gp records a good Frobenius whose characteristic discriminant is nonsquare modulo that degree. Such Frobenius cannot preserve a cyclic subgroup of that order. It suffices to test the first curve because the two elliptic curves are quadratic twists of one another, which changes the Frobenius trace by a sign away from the twisting primes. Equivalently both are twists of the Jacobian of the same quartic V. Rational degree-two isogenies are excluded by the irreducible two-division cubic.
