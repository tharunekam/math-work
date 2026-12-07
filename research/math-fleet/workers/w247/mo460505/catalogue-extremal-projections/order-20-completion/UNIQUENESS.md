# Uniqueness for C10 × C2 when its order-five subgroup fixes a single point

**Theorem.** Let a 2-(66,6,1) design admit C10 × C2 as a group of automorphisms. If its subgroup of order five fixes exactly one point, the design is isomorphic to the Banakh–Hetman–Ravsky example. Hence a point pencil in a (133,3,13) geometry cannot admit such an action.

The original construction and eleven published orbit representatives are in [Banakh, Hetman and Ravsky, §3, Example 3.1](https://arxiv.org/html/2507.16009v5#S3). The complete split-case calculation in README.md yields the 24 explicitly isomorphic coordinate representatives. The remaining case has the following arithmetic obstruction.

## Why the point orbit structure is forced

Write F=C5 for the order-five subgroup and K=C2 × C2 for the subgroup of involutions together with the identity. Write ∞ for the unique F-fixed point, which is fixed by K as well. On the remaining points F has thirteen regular orbits. An involution h in K that preserves one of these orbits fixes it pointwise: the permutations commuting with a regular five-cycle on that orbit are its five translations.

Every involution on the 66 points has at most sixteen fixed points. Indeed, for a moved point x, there is just one invariant block through it, the block of x,hx. This contains at most four fixed points. Each of the other twelve blocks through x has at most one fixed point, since two such points determine an invariant block. Equality sixteen is impossible. It would require the block of each moved pair to contain exactly four fixed points. The 25 moved pairs would then give 25 different blocks, each using six distinct pairs of fixed points. This requires 150 fixed pairs among just 120 possible pairs.

If h fixes t of the thirteen F-orbits, it therefore fixes 1+5t ≤ 15 points. The number of fixed points of an involution on 66 points is even, so t is odd and equals one. The unique stable F-orbit for h is preserved by all of K, since K is abelian. Every involution thus stabilizes that same orbit. Each of the remaining twelve F-orbits has trivial stabilizer in K. They split into three regular K-orbits. Restoring the F-points gives three regular G-orbits, one five-point orbit and ∞. This is precisely the action analyzed in README.md.

## Parity eliminates the together arrangement

Suppose the five-point orbit D and ∞ form one block. The earlier stabilizer argument forces three short block orbits of length ten, one for each nonzero h in K, and five ordinary orbits of length twenty. On the three regular point orbits A,B,C each h-stabilized short representative consists of one h-pair from that orbit. After exchanging B and C if required, the five ordinary representative profiles are

    A B C D
    0 2 3 1
    2 2 2 0
    2 2 2 0
    2 3 0 1
    3 0 2 1

Identify G/F with the Klein four-group K, using additive notation and projection π. For every pair consisting of a point on A and a point on B, its orbit under G is specified by a difference in G. The twenty differences must each occur once. Their projections have sum zero, since each of the four values of K occurs five times and the sum of all four is zero.

The h-short orbit covers exactly the two differences d and d+h between A and B, for some d. Their projected sum is π(h). The three involutions have images equal to the three nonzero vectors of K, whose sum is zero. No ∞-block meets both A and B. Thus the five ordinary orbits must also contribute projected sum zero.

The two 2-by-2 A,B rectangles each contribute zero: every A-coordinate and every B-coordinate is repeated twice. In the only other nonempty rectangle, two A-points occur with three B-points. The projected sum is precisely the sum of the two A-coordinates, because each A-coordinate occurs three times and each B-coordinate occurs twice. Those two A-points lie in different F-cosets. Otherwise they would already be together in one of the five-point parts of the ∞-pencil. Their projections are different, and their sum in K is nonzero. This contradiction eliminates the together arrangement.

The adjoining verifier exhausts the five-row profiles, checks the two representatives resulting from interchanging B,C, and checks the rectangle parity identities directly. The split calculation and this obstruction together prove the stated uniqueness result. The remaining possible order-five action on any different direction design has six fixed points (or there is no such group): if F fixes at least two points, every block through two fixed points is pointwise fixed because a nonidentity permutation of order five on six points has only one fixed point. The fixed points thus form a subdesign. For a moved x, at most one invariant block can contain x, with at most one fixed point in that block and at most one per other block through x. Therefore at most thirteen points are fixed. The only 2-(f,6,1) design size between six and thirteen is six.
