# Parallel affine-offset cells: distance-pair difference obstruction

Research only. Work in E=Z[omega], N(x+y omega)=x²−xy+y². Let Q be a squarefree product of distinct split primes. At each p|Q select one root r of r²+r+1=0, and let u=x+ry, v=x+r'y (r' is the other root). Thus N(z)=uv mod p. Via CRT, regard u,v as maps to Z/Q.

Let A0 and B0 be nonempty finite subsets of the two colors with u(a)=d for every a in A0 and u(b)=c for every b in B0, where c−d is a unit modulo Q. Other selected primes and other cells in either color are unrestricted. Let V={v(a):a in A0}, W=V−V, q=|W|−1; let t=|B0| and D be the complete positive mixed squared-distance palette of both colors, K=|D|.

**Theorem:** K(K−1) >= q ceil(t/2), with q >= |V|−1. Moreover each nonzero w∈W forces at least ceil(t/2) ordered pairs (L,L')∈D² whose difference is (c−d)w modulo Q. This holds without radius, no-wrap, rectangularity or density hypotheses.

Proof. For each nonzero w choose distinct actual pins a,a' with v(a)−v(a')=w. For any b∈B0,
N(b−a')−N(b−a) ≡ (c−d)(v(a)−v(a')) mod Q.
Since c−d is invertible, different w give disjoint difference classes, all nonzero. For fixed a≠a', two specified real distances from a and a' constrain b to the intersection of two circles; subtracting their squared-distance equations gives a line, whose intersection with a circle contains at most two points. Thus at least ceil(t/2) distinct ordered label pairs occur in the class. Summing disjoint classes gives the theorem. Fixing one v0∈V gives |V| distinct differences v−v0, proving q≥|V|−1. This counts actual ordered label pairs, not a presumed attained arithmetic envelope.

If Q is prime, Cauchy–Davenport also gives q≥min(Q,2|V|−1)−1. If the Euclidean diameter of A0 is < Q, its v-residues are distinct: equal u and v imply x,y congruent mod each p (distinct roots), hence a−a'∈Q E and any nonzero such vector has norm ≥Q². Thus if |A0|≥δm and |B0|≥ηn with fixed δ,η>0 and diameter(A0)<Q, K≥sqrt((δm−1)ηn/2). In particular, for m=floor(n/H) fixed H, this excludes an o(n/sqrt(log n)) certificate in this regime. The estimate can apply even when the target diameter is arbitrarily large; it counts pairs rather than only pinned circle capacity. If |V| is small because of wrap or if every occupied cell pair has few mismatched primes, the bound may be weak.

**Strengthening for multiple cells.** Let B_j have common u=c_j (c_j−d a unit), all within the same A0 pin cell. For a residue w'≠0 define b(w')=max_{j: w'∈(c_j−d)(W\\{0})} ceil(|B_j|/2), with empty max zero. Then K(K−1)≥sum_{w'≠0} b(w'). More generally use all eligible pin/target cell pairs, possibly different pin offsets d, but a common modulus Q and fixed projections; take the maximum per residue. Proof identical, using disjoint residue classes. Do not add bounds across different moduli without accounting for overlap.

No historical novelty asserted; no root solution. Same-worker mathematical review: signs follow from subtracting v(a') and v(a); nonzero class relies on unit, not simply nonzero in composite modulus; circle intersections use distinct pins because w≠0. Q=1 provides no nonzero class. The diameter consequence is optional, not used in the main theorem.
