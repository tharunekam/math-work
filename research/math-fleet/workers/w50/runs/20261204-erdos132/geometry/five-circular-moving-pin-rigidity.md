# A free moving fifth pin forces a small board

Normalize the supporting circle to unit radius and center zero. Let A be a finite set of at least four distinct fixed points of this circle. Let K be a real subfield containing the real and imaginary parts of A and all the constant squared distance values. Let r be a unit complex number transcendental over K(i). Assume every distance on the board has square in the union of those constant values and the numbers |r−a|² for a in A. Both A and r belong to the board.

The board is contained in

    A ∪ {0} ∪ {λr : |λ|=1 and λA=A}.

In particular it has at most 2|A|+1 points. When A has no nonidentity rotation about zero, there are at most |A|+2 points. The sharper statement does not require an external upper bound on concyclic sites.

## Proof

Write t=r. All allowed squares are evaluations of Laurent polynomials in K(i)[t,t⁻¹] of degrees between −1 and 1. The variable value attached to a is 2−conj(a)t−a/t. Distinct Laurent polynomials evaluate distinctly because r is transcendental. Conjugation of values corresponds to conjugating coefficients and exchanging t with t⁻¹.

For any site x, subtract the squared distances from x to three distinct members of A. The equalities
     
    |x−a|²−|x−b|² = x(conj(b)−conj(a)) + conj(x)(b−a)

give an invertible linear system for x and its conjugate. Three distinct points on a circle are noncollinear, which proves invertibility. Hence x=c+λt+μ/t for c,λ,μ in K(i). The coefficient of t² in |x−a|² is λ conj(μ), and must be zero. If μ≠0 then λ=0, and the coefficient of t² in |x−t|² is −conj(μ), also impossible. Therefore x=c+λt.

If λ=0 then x=c. The square |c−t|² is constant exactly when c=0. Otherwise its coefficient of t forces c=a for whichever moving chord it equals. This lists all fixed sites.

Suppose λ≠0 and a∈A differs from c. The coefficient λ(conj(c)−conj(a)) of t in |x−a|² is nonzero. A moving chord is therefore forced. The modulus of that coefficient and the constant coefficient satisfy

    |λ| |c−a| = 1,       |λ|²+|c−a|²=2.

Their difference after doubling the first identity gives (|λ|−|c−a|)²=0. Thus |λ|=|c−a|=1. At least three fixed pins differ from c, so their unique unit circumcircle is centered at c and at zero. It follows that c=0. Comparing the coefficient of t for each a now assigns some b∈A with λ conj(a)=conj(b), or b=conj(λ)a. This permutation of A shows λA=A. The rotations stabilizing a finite set of nonzero complex points act freely on that set, so their group has size at most |A|.

## Consequence for the eight-chord five-pin host

Take A={p,p⁻¹,q,q⁻¹} with four distinct internal chord values, and take r as the fifth pin giving four more. Any nontrivial rotation stabilizing this four-element A would have order 2 or 4 and would imply −A=A. A centrally symmetric set of four unit points consists of two antipodal pairs and has at most three distinct chords (a diameter and the two lengths between the pairs). Thus A has trivial rotation stabilizer. If r is transcendental over the real coordinate field of the first four pins adjoined i, there are at most six sites, including the optional center.

For a board with seventeen sites in this stratum, r must therefore be algebraic over the four-pin field. This controls fibers over each fixed four-pin core. The remaining arithmetic question concerns simultaneous nonconstant variation of that core. The result is an ordinary characteristic-zero proof.