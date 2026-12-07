# An arithmetic constraint for each marked site of a one-rare configuration

Normalize a diameter pair to 0,1. Write R for the ring generated over the integers by rotations between equally long directed displacements. The principal-divisibility theorem implies 1/(z−w) belongs to R for any two distinct sites. In particular for each non-anchor z, a_z=1/z belongs to R and u_z=a_z−1 is a unit, with inverse z/(1−z).

For distinct non-anchor sites w,z one has the exact identity

    (a_w−a_z)(a_w+1/(z−w))=a_w².

Thus u_w−u_z divides (1+u_w)². Fix the marked site w. In the single localization R_w=R[1/a_w]=R[w] the difference u_w−u_z is a unit: its inverse is w²(a_w+1/(z−w)). Consequently x=u_z/u_w and y=(u_w−u_z)/u_w are both units of R_w and x+y=1. Different z give different x. All n−3 solutions use a common ring for this w. The localization can be omitted whenever w belongs to R. In particular this holds for an equilateral apex over the diameter pair, since that apex is itself a realized rotation. At a midpoint one need only adjoin 1/2.

If R_w^× has finite torsion-free rank r_w, then the group R_w^× × R_w^× has rank 2r_w. By Beukers and Schlickewei's Theorem 1.1, this gives n−3 ≤ 2^{8(2r_w+1)} for every marked w. This is an obstruction conditional on the rank, and does not bound the rank for a general rotation ring. Source: https://matwbn.icm.edu.pl/ksiazki/aa/aa78/aa7826.pdf (The equation x+y=1 in finitely generated groups, Acta Arithmetica 78 (1996)).

For any ring homomorphism R→k to a finite field, each image of a_z avoids 1, because a_z−1 is a unit. If two different marked sites have equal a-residue, their common residue is zero by the displayed identity. At most |k|−2 of the n−2 reciprocal residues can therefore be nonzero. At least max(0,n−|k|) sites have vanishing reciprocal. A statement with all non-anchor residues distinct would be false. This conclusion does not require characteristic two, a valuation extending the specialization, or preservation of the ordering of the real distances.

The Lean source uses the actual normalized upstream distance predicate for the divisibility conclusion. Its algebraic residue count and localization formula are separated for reuse. The exact finite audit uses rational sites and the smallest rational localization containing all inverse differences, as a test of the algebraic hypotheses. These rational configurations are not asserted to have one rare distance. The unrestricted planar theorem remains open.
