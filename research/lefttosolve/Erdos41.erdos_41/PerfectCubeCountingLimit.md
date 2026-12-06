# Perfect-cube counting limits for an infinite B₃ set

Let C(N) count the positive members of A up to N. If C(n³)/n converges to a real c, then c=0. In particular, if the normalized counting sequence in the upstream Erdős 41 statement converges, its liminf is zero. The argument does not assume a predetermined value or lower bound for c. It leaves open nonconvergent normalized counts with positive liminf.

Suppose c>0 and choose an integer P with cP>1. Given L let B=108·4^L. At scale k<L take r=8^k and h=4^(L−k). For every integer b in [r,5r) one can place a cubic interval [u³,(u+h)³] inside [bB³,(b+1)B³]. Scale both cube roots by Pv. The number of A-points in the resulting half-open interval, divided by v, tends to cPh>h. There are finitely many cells, so for every sufficiently large v every such cell contains at least vh elements. Write H=(BPv)³, so these cells are (bH,(b+1)H].

For r≤i<2r and 2r≤j<3r, choose x in cell i, y in cell j and z in cell i+j. They satisfy x<y<z and −2H≤x+y−z≤2H. Each scale supplies r²(vh)³=v³64^L triples. Their ordered coordinates recover i and j, and i determines k. The B₃ property makes x+y−z injective on these triples. Indeed x+y−z=x'+y'−z' implies equality of the multisets {x,y,z'} and {x',y',z}. Since z is neither x nor y, we have z=z', and then x=x' and y=y' by their ordering. Consequently L v³64^L≤4H+1. Choosing L=4(108P)³+2 and v≥1 gives a contradiction. The elementary cube placement and cardinality identities are in CubicLimitCells.lean.

The proof's convergent-count premise is stronger than the negation of the upstream conjecture. The finite signed-packing bound, in contrast, applies to arbitrary B₃ sets.

The Lean statement `CubicLimitZero.tangent_zero` uses an arbitrary nontrivial filter refining atTop. It therefore also excludes a nonzero homogeneous limiting profile along an arbitrary subsequence across every fixed integer dilation, without assuming convergence of the full sequence.

Martin Helm proved in 1996 that an infinite B₃ sequence cannot satisfy C(N)∼αN^(1/3) for a positive constant α. The convergent-profile conclusion above recovers that published result. The finite packet, fixed-dilation, and bilateral-frequency criteria have their precise assumptions recorded in the corresponding worker modules. [Martin Helm, “On the Distribution of B₃-Sequences,” Journal of Number Theory 58 (1996), 124–129.](https://doi.org/10.1006/jnth.1996.0069)
