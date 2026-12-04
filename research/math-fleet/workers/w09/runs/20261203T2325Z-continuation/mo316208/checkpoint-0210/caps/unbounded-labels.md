# Finite domain for an unrestricted low label

Consider a finite partial upper cap with radius C and a specified set of fixed arcs. Write Hᵤ = n − u and encode Hᵤ → l with orientation ε = 1, and l → Hᵤ with ε = −1. The symbolic cost has simple poles at z = u ± l. At either pole the residue is ε/(2(z − u)).

Let U be the set of offsets having an unfilled incoming or outgoing slot. Let A contain every integer midpoint of an available new high–high arc and every integer pole where the fixed arcs have nonzero aggregate residue. The half-integer poles participate separately in the final equations.

At any integer pole z outside A, only newly introduced long arcs can supply a nonzero residue. Collect the participants as offsets u₁,…,uₖ and orientations ε₁,…,εₖ. They satisfy

$$\sum_i \frac{\varepsilon_i}{z-u_i}=0.$$

The participating offsets are distinct. Two arcs on the same offset that use the same pole have the same low label. Equal orientations violate the slot degree, and opposite orientations form a directed cycle of length two. Neither can occur on a Hamiltonian path.

For each participant u define D(u) to be the least common multiple of all positive differences |u − v| with v in U other than u. Set the empty least common multiple to 1. Then |z − u| divides D(u). Fix any prime p and write a for the valuation of z − u at p. If a is positive, the largest valuation among all |z − uᵢ| must occur at least twice. Otherwise, multiplying the displayed equation by the common denominator and reducing modulo p would leave exactly one nonzero term. One can therefore choose a different participant v with valuation at least a. Then pᵃ divides (z − u) − (z − v) = v − u. This holds for each prime power dividing |z − u|, as required.

A complete finite domain for each unfilled slot is obtained as follows.

1. At offset u, enumerate u ± d with d dividing D(u).
2. At each non-anchor candidate pole retain a slot orientation only if some nonempty subset of the available oriented offsets has zero signed reciprocal sum and uses that orientation, with at most one participant per high offset.
3. Include every anchor as an allowed pole for each slot.
4. A bridge of positive label l requires both u − l and u + l to survive for its orientation. Remove labels already used in the same low direction and arcs reversing a fixed edge.

The resulting candidates contain every completion using positive integral low labels. Exact rational pole equations, degree constraints, uniqueness of low incoming and outgoing arcs, and cycle checks determine which candidates form a completed upper cap. The method applies when fixed arcs have a nonzero residue at some poles, provided those integer poles are included in A and their residues are carried into the equations. A negative result for one such fixed partial covers only its indicated choices of fixed arcs.

For the nine-hole C=77 packing from seed 931, the fixed arcs have zero aggregate residue at every pole. The only surviving new long arcs after domain filtering are low 1 → H₄, H₂ → low 10, and H₂₇ → low 2. There are nineteen potential new high–high arcs. The exact degree and residue equations admit no completion. An independent polynomial enumeration recovered the same three long arcs. A separate search releases up to two old arcs and recomputes both the fixed charges and the full admissible domain.
