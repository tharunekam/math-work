# Rational squared radial coordinates in a regular host

Let B be a nonempty subset of a rotated, translated and scaled regular polygon of circumradius R>0, with b distinct sites. Let p differ both from its center and from every point of its circumcircle. Suppose the squared normalized radius k=|p−o|²/R² is rational. If a planar configuration containing B and p realizes d positive distances, then **b≤d+4**. For rational normalized radius the bound improves to b≤d+2. No density assumption on the subset B is required.

More precisely, put the center at zero and R=1. If two positive distances from p to B are equal, the direction of p is a reflection axis of the host. Every relative angle between this direction and a host vertex is then a root-of-unity angle. Off the reflection axes all b spokes have distinct lengths, which already gives b≤d. On an axis, write u for the relative direction of a vertex, v for a ratio of two host vertices making a positive chord, r=√k>0 and T(z)=z+z⁻¹. A coincidence is exactly

    r² − r T(u) + T(v) − 1 = 0.

Both traces are algebraic integers. Transitivity of integrality makes r an algebraic integer, so k is a rational algebraic integer and is an ordinary integer. A spoke equal to a unit-circle chord has length at most 2, hence r≤3. Radii zero and one were excluded. When k is a perfect square the earlier all-orders rational classification leaves r=2 with squared lengths 1 and 3, and r=3 with squared length 4.

## Orders for nonsquare k

Write m=ord(u), n=ord(v)≥2, A=φ(m), B'=φ(n), and D for the positive fundamental discriminant of Q(√k). The possible pairs (k,D) are (2,8), (3,12), (5,5), (6,24), (7,28), (8,8). Use the normalized absolute trace E in any finite normal field containing the quantities. The trace of v is μ(n)/B', obtained by summing primitive roots of unity. In particular |E T(v)|≤2/B'.

We claim |E(r T(u))|≤2√(kD)/A. If r is outside Q(u), its two extensions over Q(u) cancel. Otherwise the quadratic character of Q(r) on the units modulo m is the lift of the primitive quadratic character χ_D of conductor D, so D divides m. The average of r u is √k/A times a Gauss sum at a primitive additive character modulo m, up to sign. Its absolute value is at most √D. To see this, expand the coprimality condition for the primes dividing m but not D by inclusion–exclusion. In each term, factoring out the selected squarefree divisor e leaves a complete χ_D-weighted additive sum at modulus m/e. The unrestricted sum vanishes by summing the translates by D unless m/e=D. The sole possible surviving term has absolute value √D by the primitive Gauss identity. For u⁻¹ the same argument holds. Taking the trace of the coincidence equation therefore gives

    k−1 ≤ 2/B' + 2√(kD)/A.

The real cyclotomic fields Q(T(u)) and Q(T(v)) each lie in the field obtained by adjoining √k to the other. For orders greater than two their degrees are A/2 and B'/2. If m,n>2, this gives A≤2B' and B'≤2A. If either order is at most two the other totient is at most four. Consequently A≤max(4, floor((4+2√(kD))/(k−1)))≤12 and B'≤max(4,2A)≤24. These are global order bounds. The elementary prime-power formula gives φ(q)≥√(q/2), so m≤288 and n≤1152 suffice when enumerating the orders.

## Exact enumeration

For each primitive order the monic minimal polynomial of T is the squarefree part of the resultant of Φ_m(X) and X²−TX+1. Substitute (T(v)+k−1)²=k T(u)² and eliminate the spoke trace. Monic polynomial division excludes 1,409 of 1,414 admissible ordered triples (k,m,n). In each surviving case use L=lcm(m,n,D) and the ordinary embedding ζ_L=exp(2πi/L). Compute √k as √(k/D) times the positive quadratic Gauss sum and check every primitive unsigned angle directly in Q[X]/Φ_L. This final step retains the physical sign of √k. The six rows below give all nonsquare matches. Angles are fractions of a full turn up to sign.

| k | spoke angle | chord angle | squared chord length |
|---|---|---|---|
| 2 | 1/4 | 1/3 | 3 |
| 2 | 1/8 | 1/6 | 1 |
| 2 | 1/24 | 1/12 | 2−√3 |
| 2 | 7/24 | 5/12 | 2+√3 |
| 3 | 1/4 | 1/2 | 4 |
| 3 | 1/12 | 1/6 | 1 |

No two of these four squared lengths for k=2 coincide. A regular 24-gon realizes all four for p=√2 on its vertex axis. This demonstrates sharpness of the overlap count, without making a claim about sharpness of the bound on d.

A fixed vertex of B sees at least ceil((b−1)/2) chord lengths, since only two points of the circle can lie at any positive distance from it. Likewise p sees at least ceil(b/2) spoke lengths. Their intersection has at most four values by the table and the rational case. Since the two ceilings sum to b, their union realizes at least b−4 positive distances. The same argument using the rational radius table gives b−2 there.

Executable enumeration: check_quadratic_radial_chords.py. Saved exact output: quadratic-radial-chords.json. The unrestricted geometric estimates and the finite cyclotomic computation are ordinary mathematics and exact polynomial arithmetic. The complete Erdős 132 theorem has additional configurations.

Character and conductor conventions: [Evertse, Characters and Gauss sums](https://www.math.leidenuniv.nl/~evertsejh/ant16-4.pdf).
