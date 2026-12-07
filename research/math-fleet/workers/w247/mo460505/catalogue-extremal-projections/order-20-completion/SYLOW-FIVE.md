# The 5-part of the automorphism group of any 2-(66,6,1) design

**A Sylow 5-subgroup of the automorphism group has order at most five.** The Banakh–Hetman–Ravsky design attains five. The conclusion concerns abstract 66-point designs and requires no ambient 133-point geometry.

Every nonidentity automorphism of order five fixes either one point or a block of six points, as proved in UNIQUENESS.md. An element of order 25 is impossible: its fifth power would fix one or six points, whereas the remaining points must lie on 25-cycles of the original element. Neither 65 nor 60 is a multiple of 25.

Suppose an elementary abelian group H of order 25 acts. Let a be the number of points fixed by all of H, and let b,c count its orbits of sizes 5 and 25. Then a is 1 modulo 5 and at most 6. For each of the six order-five subgroups J, its fixed count equals a+5b_J, where b_J counts five-point orbits having kernel J. If a=6 then every b_J=0, contrary to 25 not dividing 60. Hence a=1. Each b_J is at most one, and 65=5b+25c forces b=3,c=2. The three five-point orbits E1,E2,E3 have distinct kernels J1,J2,J3. Write A,B for the regular 25-point orbits, and ∞ for the fixed singleton.

At ∞ the other 65 points partition into thirteen five-sets. Every part meeting a regular orbit has stabilizer of order five: it has orbit size at most thirteen and a nontrivial orbit of any stabilizer in a regular set has the size of that stabilizer. That part is an entire coset of an order-five subgroup in A or B. Its five translates partition that regular orbit. The other three parts are invariant and are exactly E1,E2,E3. Let H_A,H_B denote the subgroups defining the cosets through ∞ in A,B.

Each J_i fixes the block {∞} ∪ E_i pointwise. For its order-five action, the twelve exterior five-point orbits are assigned in pairs to the six fixed points, through the unique home-block construction in FULL-GROUP-CLASSIFICATION.md. The two small orbits E_j, E_k already belong to ∞. The five J_i-cosets in A and the five in B therefore belong to the five points of E_i. Each of the two assignments is equivariant under H/J_i and must be a bijection between transitive sets of size five. In particular H_A and H_B both differ from all three J_i, since a regular coset in an ∞-block cannot also be in a home block at a different point.

There are now 13 blocks through ∞ and 30 further blocks, each joining a regular J_i-coset with one point of E_i. These are all the nonregular block orbits. Indeed, a six-block stabilized by an order-five subgroup must consist either of its fixed points or of a fixed point and a moving five-orbit. For any J_i these are precisely its fixed block and the twelve home blocks. For any other subgroup the fixed point is ∞. A block stable under the whole of H would be a union of point orbits and would likewise already pass through ∞. The remaining 100 blocks consequently give four regular block orbits.

In each regular point orbit, unordered pair orbits correspond to the twelve nonzero group differences modulo sign. The cosets of the four distinct subgroups H_A,J1,J2,J3 consume eight such classes in A, two per subgroup, and analogously in B. Only four internal pair classes remain in each column. On the four remaining representatives write x_r,y_r for the numbers of A- and B-points. Then

    sum_r binom(x_r,2) = sum_r binom(y_r,2) = 4.

Since binom(x,2) ≥ x−1, each column sums to at most eight and its sum of squares is at most sixteen. But none of the 43 earlier blocks meets both A and B. Therefore all twenty-five A,B differences must be realized in the four ordinary representatives, giving sum_r x_r y_r = 25. Cauchy–Schwarz bounds this sum by sixteen. This contradiction rules out H.

Every finite 5-group of order at least 25 contains a subgroup of order 25, and the two possibilities of that order have both been excluded. The adjoining small arithmetic check independently lists the possible four-entry internal-pair profiles and verifies their maximum scalar product.
