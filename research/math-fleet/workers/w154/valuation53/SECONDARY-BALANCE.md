# Where the secondary exponent comes from

Let q = 970157363036161, e = v₅₃(n), f = v_q(n) and a = v₂(n). Assume n is unitary perfect, e = 2²³t with t odd, and every repeated odd prime lies in {53,q}. The earlier level-23 argument makes f a positive multiple of 128.

**Either q¹²⁶ divides at, or n has a simple odd prime divisor p ≥ 7761258904289287 with q dividing p+1.** This holds for arbitrarily large t. The threshold equals 8q−1.

## Valuation identity

The residue of 53^(2²³) modulo q² is 252783321508631970833229516182. Adding one gives q times 260559091895703, which is positive and smaller than q. Odd-exponent lifting therefore gives

    v_q(53^e + 1) = 1 + v_q(t).

Let R be the product of all unitary components other than the component on 53. Since the full product equals 2n, it follows that

    f = 1 + v_q(t) + v_q(R).

In particular q¹²⁷ divides R if q does not divide t. Another consequence of the unitary product holds for the full components. The odd parts of 53^e+1 and q^f+1 are coprime. A common odd prime would occur squared in 2n, hence would equal 53 or q. Each of these is excluded by its own component.

## Bounding the binary contribution

Modulo q², the residue of 2^(q−1) is 172124909739619988396262886842, which equals 1 + 177419577789881q. For a positive, ordinary multiplicity lifting at q gives

    v_q(2^((q−1)a) − 1) = 1 + v_q(a).

The binary component 2^a+1 divides this integer, because q−1 is even. Consequently its contribution is at most 1+v_q(a), whether or not it supplies q.

If q¹²⁶ fails to divide at, then a is positive and v_q(a)+v_q(t) ≤ 125. The components on 2 and 53 together contribute at most 127 to f. An additional prime must supply q. The q-component is 1 modulo q. Each remaining odd prime p lies outside the two exceptions, occurs simply, and has q dividing p+1.

Such an odd prime has the form 2iq−1 for positive i. The first three candidates have proper factors 12289, 3 and 5 respectively. The fourth, 7761258904289287, is prime by its recursive Lucas certificate. This last primality check establishes the exact threshold among primes in that progression. Membership in a unitary-perfect number imposes further constraints.

The standard-library script `verify_secondary_balance.py` checks the two residues, the order of 2, the Lucas proofs and 1,080 prime-power control instances. The accompanying Lean modules record seven named targets in the pinned research suite. Their individual kernel verdicts are tracked by that suite. The uniform upper bound on a required by the public parent remains open.
