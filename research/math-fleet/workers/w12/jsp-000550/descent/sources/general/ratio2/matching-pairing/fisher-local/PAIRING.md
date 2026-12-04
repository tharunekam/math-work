# The matching-summand Cassels–Tate pairing is zero

For coefficient two and root class seven, take the two independent matching classes modulo the five global controls, with masks 8404992 and 10649644. Their Cassels–Tate pairing is 0 in Q/Z, equivalently +1 in the Hilbert-symbol convention. The restriction to the full seven-dimensional matching Selmer summand is therefore zero. The five control classes come from rational points, all their pairings vanish, and an alternating pairing on the remaining two-dimensional quotient is determined by this single value. The computation leaves the Mordell–Weil rank open. The classes can still pair against classes outside the matching summand.

## Global inputs

The adjacent verified directory certifies conic points and a nonsingular binary quartic for each of the three classes, with common invariants and a confirmed map to the same elliptic curve. Its global Fisher verifier constructs the exact cubic invariants and a square root of their product. The formula used here is Theorem 3.1 in Tom Fisher, “On binary quartics and the Cassels–Tate pairing,” doi:10.1007/s40993-022-00376-z, https://arxiv.org/abs/2208.14977. In the order 8404992, 10649644, 2277420 write a for the leading coefficient of the second quartic, g for the first, and γ for the φ² coefficient specified in that theorem.

charts.gp supplies three nonsingular 2×2 coordinate changes M over the pair field K, expressed in its integral basis. For each, apply g'(X,Z)=g(M(X,Z))/det(M)². Common I,J are preserved. Write (u,v) for the first column of M. The original Fisher identity H²=zG gives the exact multiplier H(u,v)/(det(M)z) for the change of the cubic-invariant squareclass. charts_verify.gp checks equality of the new exact cubic invariant with the old one times the square of this multiplier. The product verifier then reconstructs the new m and γ. The transformations permit integral coefficients and a unit discriminant for g at all primes outside 2,3,5,7,509, as checked by ideal arithmetic. Rescaling a by a rational square has no effect on any symbol. Rescaling γ by a single rational nonzero scalar has no effect on the product by Hilbert reciprocity. These scalings make a and γ integral.

## Places of good reduction

Let S contain the primes of K above 2,3,5,7,509. For every finite P outside S, g is integral with unit discriminant, and γ is an integral primitive binary quadratic at P. All residue fields there have at least 11 elements. The Hasse bound for the smooth genus-one reduction gives more than four rational points. At most four lie above the at most two roots of γ. We may therefore choose a residue point away from γ=0 and lift it to a local point on the smooth projective curve by Hensel. At that point γ is a unit. If a is a unit too, the two units have odd-place Hilbert symbol +1.

Let I be the integral ideal (a) with all S-valuations removed and b the leading coefficient of γ. Exact ideal operations prove that b is a unit at every P dividing I, and the discriminant of γ vanishes modulo every such P. Concretely the verifier removes repeated common ideal divisors from I and (disc γ) until it obtains the unit ideal. Thus γ reduces to b times the square of a linear form over the odd residue field. At the chosen local point its value has residue character (b/P). The local Hilbert symbol equals (b/P) raised to the valuation of a. Consequently the complete product outside S is the quadratic Jacobi symbol for multiplication by b modulo I.

Here O_K/I is a cyclic ring Z/N. The integral-basis HNF of I has Smith invariants N,1,…,1, its first column represents N·1, and reduction of b modulo I gives the integer r shown in pairing.json. The HNF verifies that 1 has additive order N and the whole ring has N elements. Hence every residue field over a rational prime p dividing N is F_p, and its exponent in N gives the corresponding multiplicity. The ordinary Jacobi symbol (r/N) gives the entire good-place contribution, −1. This argument requires no factorization of the 120-digit N.

## Remaining places

places.gp records a projective parameter at each of the 22 finite places in S. At each the verifier tests that g is a nonzero local square and γ is nonzero, then evaluates the Hilbert symbol. For every odd place the residue-field formula also computes it directly. At the second dyadic place a is a local square. At the first, the local extension K_P/Q₂ has degree 12, so its squareclass dimension is 14. Thirteen explicit norms from K_P(√a) have independent classes, measured by valuation parity and the unit-group logarithms modulo P^(2e+1). The local norm theorem for a quadratic extension gives norm-subgroup index two, proving these 13 rows span it. The class of the evaluated γ lies outside that subgroup. The check supplies a second calculation of the dyadic Hilbert symbols.

At all three real places, x=0 gives g(0)>0. The signs of a and γ(0) give the real contributions. Complex places contribute +1.

| Set of places | Negative factors | Product |
|---|---|---|
| Finite places above 2,3,5,7,509 | First above 2 and fourth, seventh, ninth above 3 in the recorded PARI order | +1 |
| Three real embeddings | Second embedding | −1 |
| All other finite places | Whole product through the cyclic residue ring | −1 |
| All places | | +1 |

## Reproduction

Use PARI/GP 2.17.2 with the previously recorded runtime library path. Run replay.py with --gp pointing to that executable. It reconstructs the original quartics and Fisher invariants, checks the chart changes, computes the ideal identities, verifies the 25 supplied local witnesses, and prints pairing.json. The first two frozen quartic packets and the global Fisher packet remain dependencies. No bound on a missing class group or assumption of finite Tate–Shafarevich group enters this calculation.
