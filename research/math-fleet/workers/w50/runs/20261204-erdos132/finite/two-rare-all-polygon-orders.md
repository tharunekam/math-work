# Two rare distances on all unions of concentric regular polygons

The uniform bound in all-regular-polygon-orders.md resolves the divergence question for this family. A second, finite exact argument establishes the two-distance assertion on the same family for every total order at least five. This is a computer-assisted mathematical result. The finite field arithmetic below is performed in characteristic zero; the checker receipt is separate from a Lean kernel proof.

## Finite reduction

Write n ≥ m for the orders, N=n+m, and R for the number of rare lengths. For nondividing orders, 2N ≤ 5R. For a phase outside the 2n-th roots when m divides n, N ≤ 4R. Both inequalities rule out R ≤ 1 when N ≥ 5. In the remaining aligned cases the squared cosine recurrence gives:

* For n>m, 2 floor(n/2) ≤ 5R+4, so R≤1 forces n≤9.
* For n=m, 2 floor(n/2) ≤ 5D+4 and D≤2R+2, so R≤1 forces n≤25.

Thus only 35 pairs of orders with two angular parities remain. The larger order ranges from 3 to 25. All smaller unequal orders divide n, with n at most 9. Every polygon has a positive radius and the two radii differ.

## Exact test on both radius branches

If no cross distance also occurs inside a polygon, every realized distance is rare. The internal and cross spectra are both nonempty when N≥5, so there are at least two different lengths.

Otherwise select a cross length that equals a within-polygon chord. Normalize that polygon's radius to one and denote the other positive radius by r. Both choices are tested for unequal orders. For equal orders swapping the two polygons preserves the folded cross angles. Take z=exp(iπ/n), a primitive (2n)-th root, and use the integral cyclotomic ring Z[z]=Z[T]/Φ_(2n)(T). All coefficients used by the checker lie in this ring. With c=z^e+z^(-e) a folded cross direction and u a squared unit-radius internal length, the assumed match is the monic equation

    r² − c*r + 1−u = 0.

Before evaluation the squared distances are 1+r²−c_j*r for cross directions, u_i inside the unit-radius polygon and v_i*r² inside the other polygon. Ordinary internal chords have multiplicity equal to their polygon order, except an antipodal chord has half that order. Every directed angular quotient among the n residues counts m cross pairs. The checker sums the weights and verifies that they partition all N(N−1)/2 unordered pairs.

Reduce each squared distance modulo the chosen monic quadratic to a linear form A*r+B. Equal coefficient pairs form one group with their actual combined edge weight. When distinct forms do not meet at r, these groups give the entire multiplicity table. Two distinct forms with unequal slopes meet only at r=u/v where u is their intercept difference and v is the difference of slopes. They meet at a root of the monic equation exactly when u²−c*u*v+(1−u_chord)*v²=0. The checker tests this equality in the integer cyclotomic ring. A nonzero modular residue can rule it out early, and every surviving residue is checked exactly. Distinct forms with equal slopes cannot meet. At each nondegenerate special root the checker groups the homogeneous values A*u+B*v and recomputes their multiplicities. The roots r=0,1,−1 are outside the stated hypotheses. All other specializations are tested, including negative ratios.

## Reproduction and outcome

Run `node checks/two_regular_polygon_small.mjs` from this packet. The output lists all 70 angle/order strata. The computation checks 3,194 monic equations, 1,122,873 comparisons of distinct linear forms, and 544 nondegenerate specializations (counted by their monic equation). Every generic group table and every specialized table has at least two distinct lengths of multiplicity at most N. No floating-point trigonometric approximation enters the count. Small modular residues, powers and products use exactly representable integers, and cyclotomic coefficients use BigInt.
