# The integer lattice of all allowable pair-incidence columns

Let A be the 1,428 × 94,709 reduced integer matrix of the eight signed sections and three prescribed center pencils. Its nonzero Smith invariant factors are **1 with multiplicity 1,365, 5 with multiplicity 62, and 15 with multiplicity 1**. In particular A has full row rank and cokernel (ℤ/5ℤ)⁶³ × ℤ/3ℤ.

For any integer demand, give every full pair row the demand of its required-group representative. Then the demand is an integer signed sum of allowable columns exactly when the sum of demands incident with each of the 63 noncentral vertices vanishes modulo 5 and the sum over all uncovered direction pairs vanishes modulo 3. The 36 prescribed complete blocks are treated separately. The result applies both to uniform index and to nonuniform, signed demands.

Run `node verify-lattice.cjs`. The program reconstructs the allowed classes from the original signed sections and checks each six-set used in the finite witness against the exhaustively enumerated catalog. The receipt uses 87 private columns, 62 degree transfers, and 1,278 independently checked four-cycle transfers. All proof steps below take place in the additive group of integer demand vectors.

### Removing required groups and total mass

There are 1,605 uncovered pairs. The internal pairs of a required group are identified because every allowable six-set that contains two of them contains the whole group. Taking one coordinate per group leaves 87 group coordinates and 1,341 unconstrained pair coordinates. The latter are edges of a graph F on the 63 directions 4 through 66. Every edge is contained in one of the 57,612 allowable six-cliques of F.

For each required group the witness gives a private six-set containing that group and at most one member of any other required group. Subtract the demand in that group times its private column. What remains is an integer vector supported on the edges of F. Each removed six-column had ordinary degree 5 at each of its six vertices and total edge weight 15, so it preserves the required residue conditions.

If all vertex degrees are divisible by 5, then twice the total edge weight, the sum of the degrees, is divisible by 5. Together with the assumed divisibility by 3 this makes the total a multiple of 15. Subtract the appropriate multiple of the witness's designated free six-set to make the total zero.

### Degree and four-cycle transfers

For a common five-set T, the difference between the columns T∪{b} and T∪{a} transfers 5 units of degree from a to b. All other vertex degrees are unchanged. The witness lists a spanning tree of such allowed differences. Eliminate vertex degrees from the leaves toward the root, using integer multiples because the degrees are divisible by 5. The remaining root degree is zero because the total edge weight is zero.

Now every vertex degree of the remaining edge vector is zero. For four distinct vertices v,y,b,a and a common four-set T, the following signed combination of four six-sets has support on four edges alone:

[T∪{v,b}] − [T∪{v,a}] − [T∪{y,b}] + [T∪{y,a}]
= e(v,b) − e(v,a) − e(y,b) + e(y,a).

The witness specifies an order of 60 vertices for elimination. For each current vertex v its still-active neighbors form a tree of certified transfers. A tree edge b→a has a second still-active vertex y and a four-set T where all four displayed six-sets are allowable. Take the neighbor tree from the leaves toward its root and transfer the current entry at (v,b) to (v,a). The entries changed elsewhere use only still-active vertices. The final root-neighbor entry is zero by the degree equation at v. Thus all incident entries at v are zero and v may be removed. The vertices left after these eliminations are 43, 60 and 63. An edge vector supported on at most three vertices with every signed vertex degree zero vanishes over the integers: write zero for missing edges and add or subtract the three degree equations to get twice each edge equal to zero. This proves sufficiency.

### Independent congruences and Smith normal form

Each six-set has degree 5 at its six vertices and total pair count 15. Thus its image vanishes in (ℤ/5ℤ)⁶³ × ℤ/3ℤ under the displayed congruence map. The preceding integer elimination proves that its kernel is precisely the column lattice.

The degree map on the free edges alone is onto (ℤ/5ℤ)⁶³. Indeed a row dependence over the field of five elements would assign numbers t(v) to vertices with t(u)+t(v)=0 on every free edge. The verifier checks that F is connected and contains a six-clique, hence a triangle. The triangle forces all its vertex values to zero and connectivity propagates this value everywhere. Finally, adding five to the demand of any single free edge leaves all degree classes modulo 5 unchanged while altering the total by 2 modulo 3. The total class can therefore be prescribed independently. The claimed cokernel and Smith multiplicities follow.
