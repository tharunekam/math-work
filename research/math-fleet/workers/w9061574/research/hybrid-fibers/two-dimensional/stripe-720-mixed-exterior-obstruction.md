# A mixed exterior coordinate is required for a repair using primes through five million

Fix the stage-16 phases at the 17,696 ordinary primes. Call a joint order ordinary when every prime divisor belongs to `2,3,5,7,11,13,17,19,23,29,31,37,59`. Grant arbitrary residues to all 3,295 other ordinary primes through 5,000,000. Of the remaining primes in this range, 240,754 have exactly one prime divisor of the joint order outside that list, 97,268 have two, and 2,245 have three. The 148,593 old exterior primes all belong to the first group.

Even using *all 240,754* single-exterior-coordinate primes with arbitrary phases, together with the ordinary family and all admissible algebraic grids, a low share at least 8864913978715376867/33895892235441301094400 admits escaping high-coordinate lifts. Consequently every full repair preserving the ordinary phases and using additional primes through 5,000,000 requires a prime whose joint order has at least two distinct exterior prime divisors. The new families may have arbitrary exponents at their single exterior prime.

A separate calculation grants the entire original exterior roster and *all* primes at most 200,000, including mixed orders. It again grants all 3,295 ordinary additions through 5,000,000. The exterior pool in this calculation has 154,157 members. A low share of at least 1859927806284070734109/67791784470882602188800 admits simultaneous escapes. Neither conclusion asserts primality at an escaping pair.

## Conditional counting

Use a common finite torus for all orders and algebraic grids. On the ordinary-coordinate torus select a subset `B` of guaranteed survivors of the old ordinary phases and the ordinary-coordinate algebraic grids. In each coarse class modulo 2520, retain mass exactly `w/2^32` from the proof in `stripe-720-ordinary-change-budget.md`. This selection can be made on a finite refinement or by adjoining an independent continuous uniform coordinate for deterministic fractional selection. The total mass is 3194404158191562/(2520² · 2^32).

For an exterior prime p let e be its joint order, d the ordinary part of e, and q the largest prime divisor of e outside the ordinary set. Ignoring the high constraints at exterior primes other than q enlarges its hitting set. Before its projection at q can hit, the low exponent pair must satisfy a single primitive congruence modulo d. The topological distinction between a high prime occurring once or to a higher power is immaterial here: its full congruence always implies one affine line modulo q.

Write h = gcd(d,2520). To bound the mass on B where a row could activate, tabulate the coarse character modulo h. For any proposed phase c, let W be the total selected mass of the coarse cells in its level set, in units with global denominator 2520² · 2^32, and C the number of coarse cells in the set having positive selected mass. The selected activation mass in the same units is bounded above by the smaller of W and C · ceil(2^32 h/d). Take the largest such bound over all phases. When h>420 use the unconditional 1/d bound. All rational upper costs are rounded upward to units of 2^-64.

If fewer than q low-activated rows have been assigned to q, their high lines and at most one algebraic grid point cannot exhaust the q² points of the high plane. Independent CRT choices across q then avoid every row and every remaining algebraic grid. Thus eliminating any selected low point requires at least q activations in some q group. Within that group, ignore any t<q of its largest-cost rows. Saturation still requires at least q−t of the remaining rows. Its mass on B is bounded above by the sum of their individual activation costs divided by q−t. The checker tries every t and sums the best bounds for all q. Finally it subtracts the unconditional mass budget of the 3,295 fresh ordinary primes. The reported lower fractions are strictly positive.

```bash
python stripe_720_power_centers_export.py /tmp/w74-7735.json
node stripe_720_mixed_exterior_obstruction.mjs /tmp/w74-7735.json
```

The checker enumerates every prime through 5,000,000, computes each image order by modular exponentiation, verifies roster inclusion, reconstructs low directions, and recomputes each q-group bound. The saved JSON contains all nontrivial q-group receipts. This is an integer computation with a mathematical reduction, independent of a Lean kernel reduction of the full prime census.
