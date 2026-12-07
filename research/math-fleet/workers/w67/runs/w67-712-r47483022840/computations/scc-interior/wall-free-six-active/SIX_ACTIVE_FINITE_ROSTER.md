# A finite roster for the three-plus-three marked active case

In the wall-free perturbative reduction of GENERIC_ACTIVE_REDUCTION.md, suppose that there are three strictly active vertices in each part along a minimizing subsequence. The entire orientation then has at most seven vertices on each side, with possible inactive vertices distinguished by their nonempty incidence signatures on the three opposite active vertices. The following finite roster retains all such potentially violating oriented graphs, up to within-part isomorphism and part exchange. It does not assert a bound on the score for every roster member.

Number the active A and B vertices from zero to two. Encode the active matrix by the nine bits \(A_i\to B_j\) at position \(3i+j\). Active A rows are distinct and none is all ones. Active B columns are distinct and none is all zeroes. Exactly 120 of 512 labeled matrices satisfy these conditions. Permute within the two parts and allow part exchange (complement transpose). The canonical minima are masks **29, 84, 85**, representing 36, 12 and 72 labeled matrices respectively.

For each inactive A vertex its first three A-to-B bits are one of the four unused elements of \(\{0,\dots,6\}\). For each inactive B vertex its first three incoming A-to-B bits form one of the four unused elements of \(\{1,\dots,7\}\). Choose subsets of these signatures, sorted by numeric value. There are \(2^{ij}\) orientations of the remaining inactive rectangle for subsets of sizes \(i,j\). This gives exactly 113,855 shape encodings per core, or 341,565 before stabilizer quotient.

Along the chosen subsequence both part masses are below three, hence at most three at the exact minimizing limit. The one-sided excess exclusion through part mass three in ONE_SIDE_EXCESS_THREE.md requires a strictly overflowing vertex on each side of that limit. Both sides consequently have at least one inactive vertex along the subsequence. Each inactive outgoing neighbourhood must contain at least two vertices as every positive atom weighs less than one. Moreover, in either direction each inactive outgoing mask weighs strictly more than one, while each active outgoing mask and each singleton weights strictly less than one. No sum of \(k\) inactive masks can be dominated coordinatewise by a sum of \(k\) masks of the second kind. Testing multisets with repetition for \(k=1,2,3\) leaves 6,556 oriented matrices.

For each such matrix the certificate tape then decides *exactly* whether the strict outgoing pattern and the coordinate bound below one can hold in each direction. For an inactive mask \(w\) and upper mask \(u\) (active or singleton), require \(({\bf1}_w-{\bf1}_u)\cdot p>0\). Include positive coordinate rows and discard redundant nonzero nonnegative differences. Positive integral weights satisfying all rows prove feasibility: rescale the side so one lies strictly between all upper and lower mask weights, separately in the two directions. A nonempty nonnegative integral combination of constraint rows which is coordinatewise nonpositive proves infeasibility. Both kinds of certificate are checked by integer arithmetic. There are 6,412 feasible labeled matrices; 144 fail. Relabel using each canonical active core's stabilizer. The remaining numbers of distinct graphs are 1,600, 235 and 2,144, in core order, totaling 3,979. Stabilizer action re-sorts every unused signature, so inactive vertices have no unidentified permutation freedom.

## Weight constraints for the smaller roster

At the exact stationary limit both part masses exceed \(5/4\), since \((A-1)(B-1)>1/2\) and both masses are at most three. One side exceeds \(11/5\) by MASS_SQUARE_ELEVEN_FIFTHS.md. Some vertex has outgoing mass above \(27/16\) by STATIONARY_OUTGOING_CAP.md. The strict inequalities persist along the convergent subsequence. The weight-only source-price theorem VARIANCE_DUAL.md shows that the two parts together must contain at least 9 atoms below \(47/193\), 7 below \(1/5\), 3 below \(1/6\), and 1 below \(5/32\). Using atoms in place of sources weakens these necessary conditions.

For either side, write \(T_i\subseteq\{1,2,3\}\) for the nonempty signature of active opposite predecessors of vertex \(i\). Each of the three predecessor rows has outgoing mass below one. If this side has mass above \(11/5\), all three singleton signatures must occur, and each of their unique vertices weighs more than \(1/5\): all other vertices are covered by the two remaining active rows. For each threshold \(\tau\) in turn, enumerate a marked set of atoms whose weights are below \(\tau\). Set upper bounds \(u_i=\tau\) there and \(u_i=1\) elsewhere. On the high-mass side reserve \(\ell_i=1/5\) on the singleton signatures, zero elsewhere (discard impossible marked reservations). Per-row capacities after these reservations are \(b_j=4/5\) on that side, or one on a side with no reservations.

For every recipient subset \(W\) and all three-coordinate nonnegative prices \(y\), its total mass is at most
\[
 \sum_{i\in W}\ell_i+\sum_{j=1}^3 b_j y_j+
 \sum_{i\in W}(u_i-\ell_i)
       \left(1-\sum_{j\in T_i}y_j\right)_+ .
\]
This is the elementary resource-packing dual, obtained by pricing the remaining mass against the three outgoing capacities. The replay takes the minimum over 27 triples \(y_j\in\{0,1/2,1\}\), using only integer comparisons. For a qualifying set of marked atoms the full part must support its required mass, every inactive outgoing row must exceed one, and at least one such row in one of the two parts must exceed \(27/16\). Check the necessary small-atom count at all four thresholds in each possible choice of the high-mass side. The resulting **3,305 graph roster** is included verbatim. Independent choices at different thresholds are a relaxation; a listed shape is a remaining case, not a feasible stationary solution.

| Active core | Three-trade survivors | Strict weight witnesses | Canonical shapes | After weight conditions |
|---|---:|---:|---:|---:|
| 29 | 3,110 | 3,092 | 1,600 | 1,379 |
| 84 | 1,302 | 1,176 | 235 | 165 |
| 85 | 2,144 | 2,144 | 2,144 | 1,761 |

Run node verify_six_active_roster.mjs with six-active-separations.txt and six-active-orientations.tsv alongside it. The replay regenerates all 341,565 graph encodings, checks all 6,556 exact primal/dual records and compares the terminal roster byte for byte. The last TSV column identifies the high side(s) still possible, zero for A and one for B. The source score and larger active counts remain open.
