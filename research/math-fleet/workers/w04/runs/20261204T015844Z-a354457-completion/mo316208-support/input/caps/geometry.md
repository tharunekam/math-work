# Period-eight high-cap equations

Write the largest allowed label as n and the high vertices as Hᵤ=n−u, u≥0. The source packet P consists of (5,9),(10,4),(17,−3),(22,−8) and (8,2),(−1,11),(−4,14),(−13,23). The endpoint sums of the two groups are 14 and 10. Their signed reciprocal differences sum to zero independently, and both their source residues and their destination residues cover all eight classes modulo 8.

## The frozen interface

For C≥24 retain the full reflected packets (C+8j−a,C+8j−b) for (a,b)∈P and j≥0. Inward offsets are used in these ordered pairs. The first occupied slot lies at C−23. Every slot beyond C+5 is occupied, because that is the largest possible endpoint of the first omitted packet. Scanning the slots outgoing then incoming at each vertex and discarding finished vertices, the required terminal mask of a half-line search is 0x100816189f1eff9, at displacement C−23. The mask is independent of C.

For a pure high cap, fill the unoccupied slots except for a single outgoing slot at the terminal s. At every endpoint sum S require the new edges to satisfy ∑1/(a−b)=0. When C is even, the full unoccupied slot set has outgoing-minus-incoming count 1 and even outgoing-minus-incoming count −3. An even terminal gives the required high edges even surplus −4. When C is odd, the raw even surplus is 4 and an odd terminal preserves it. The mod-4 parity theorem forces the stated terminal parity. A directed degree cover must also contain no internal cycle, including cycles passing through the retained packet edges. The reference validator follows all six incoming strand classes through the half-line.

One may instead freeze every original arc with at least one endpoint greater than B≥36. In this interface the remaining arcs both have endpoints at most B. For each S≤2B let ρ(S) be the sum of 1/(a−b) over the frozen arcs with endpoint sum S. The free arcs must exactly cover the remaining slots and have signed sum −ρ(S) at that midpoint. For S>2B the entire original midpoint group is already retained. The program validate.py computes these targets with fractions. With no upper bound on cap size, any finite perturbation represented this way also admits a complete-packet interface farther inside the unchanged periodic tail.

## The three-shape obstruction

Restrict the pure high cap to translates and reverses of just the two four-edge bulk groups and the four-edge odd-difference group (3,−5,−9,−45). Evaluate the polynomial ∑(zᵃ−zᵇ) at z=i modulo 4 in the Gaussian integers. The two bulk shapes give multiples of four, even after translation or reversal. For the odd group, move its leftmost vertex to zero. The outgoing endpoints are 0,18,20,24 and incoming endpoints 45,27,25,21. Its value is 2−2i, which is 2+2i modulo four in either orientation and at every translate. The net even surplus ±4 requires an odd number of odd groups, since each contributes ±4. The total must therefore be 2+2i modulo four. Yet at C=24 the raw unfilled slots have value 1+8i, before selecting the terminal. Increasing C by one multiplies the raw value by i, since the new leading vertex has both slots free. At even C the admissible even terminal changes only the real part, leaving imaginary part zero modulo four. At odd C an odd terminal changes only the imaginary part, leaving real part zero modulo four. The three specified shapes cannot suffice at any C. This obstruction allows further midpoint shapes in the positive construction.

## Seven long bridges

For k>0 and u≥3k, let Hⱼ=n−j. The following three edges have zero total cost as a rational function of n:

* Hᵤ→2k
* Hᵤ₊₃ₖ→Hᵤ₊ₖ
* Hᵤ₋₃ₖ→Hᵤ₋ₖ

Their possible simple poles are n=u+2k and n=u−2k. The bridge contributes residues +1/(4k) and −1/(4k); the other two edges contribute −1/(4k) and +1/(4k) at the respective poles. The identity holds at all sufficiently large n, where the displayed labels are positive and distinct. Reversal of every edge negates all costs.

A forward group consumes three high outgoing slots and two high incoming slots, plus the low incoming slot at 2k. Its high even surplus equals the evenness indicator of u because the two internal arcs preserve parity. The reverse group has the opposite contributions. For even C use four forward groups with k=4,5,6,7 and odd u, and three reverse groups with k=1,2,3 and even u. The net high surplus is +1 and the even surplus is −3. A high source and a distinct high sink of the same parity consume one missing incoming and one missing outgoing slot with no change to these balances. All remaining high arcs may be assembled from same-parity, individually cancelling midpoint groups.

For each required k, bridge_cap.py enumerates one row for every permissible center u. The row covers its five high slot incidences and its mandatory color k. There are also neutral midpoint rows and two individually mandatory endpoint rows. Frozen arcs participate in cycle detection. The second SAT encoding admits all neutral midpoint arities. A found model is checked by exact rational residues across both high and low edge types and by following ten incoming high-interface ports to ten output ports. Lower ordinary-rational forests must still complete those ports into a single path for every needed bulk alignment.
