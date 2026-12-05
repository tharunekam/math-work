# Minimal exceptions for dyadic torus directions

The base restriction throughout this argument is inversion. The proper-subfield restriction used below is proved [here](README.md).

## Reduction of the universal dyadic subfamily

Let an exceptional half-degree m≥6 mean one where a direction 0<j<m yields uniformity four for inverse base and torus residue ±2^j. In the following minimality argument only the weaker property “no exceptional Frobenius direction” is needed at proper divisors, because restricting a Frobenius torus action preserves that form.

* If m is even, the [exact real-output mass](../high-weight/even-slopes/REAL-OUTPUT-MASS.md) forces v₂(j)≥v₂(m). If m is a power of two, this is impossible in the indicated range. Otherwise write m=2^v u with u odd. Some prime power p^a exactly dividing u fails to divide j. Restricting at e=2^v p^a preserves the torus direction modulo sign, and e does not divide j. It gives an exception at e≥6. Thus a least even exception has just one odd prime divisor. In the stronger minimality formulation, one can choose the least exception within any fixed v₂(m), since all these restrictions preserve v₂.
* For odd m choose a prime p with p^a exactly dividing m and p^a not dividing j. If p^a≥6, restriction to this prime power gives an exception. If p^a<6, then p^a is 3 or 5 and its exponent is one. Unless m is itself prime, take any other prime l dividing m. The divisor pl is at least 15, does not divide j, and gives an exception. Thus a least odd exception is either an odd prime power or of the form 3l or 5l with l prime. This accounts for the genuine small-field degeneracies without assuming an inverse restriction property at half-degree three or five.
* In a minimal exception m=2^v p^a, if m/p≥6 then restriction forces m/p to divide j. For odd m=3l or 5l with l≥7, restriction forces l to divide j. Moreover, at a half-degree 5l exception the reduction modulo 5 cannot be ±2, by the [slope-four certificate at m=5](../high-weight/slope-four/README.md). This leaves only directions congruent to 0 or ±1 modulo five. W23's [uniform geometric bound](../../../w23/runs/20261204-a401119/inverse-index/FROBENIUS-SLOPES-GEOMETRIC-OBSTRUCTION.md) further excludes any direction with m≥26 min(j,m−j)+72.

These implications isolate the remaining indices for this particular infinite subfamily. The unrestricted conjecture also permits torus residues other than a Frobenius action and base maps other than inversion.

The split model for indices j=ht, m=pt gives eventual periodicity in t for every fixed ratio h/p. A separate Lean calculation checks the cleared Jacobian numerator in the two-coordinate model for every dyadic slope. [Fixed relative orders](FIXED-RELATIVE-ORDER.md) · [General Lean Jacobian identities](DyadicJacobian.lean)
