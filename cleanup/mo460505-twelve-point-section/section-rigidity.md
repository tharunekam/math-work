# Rigidity of a 13-point section with twelve avoiding points

**Theorem.** Let S be a 13-point Steiner triple section of a Steiner 2-(66,6,1) design. If exactly twelve exterior points avoid every trisecant of S, then the setwise stabilizer of S is trivial.

The assertion concerns automorphisms of the full 66-point design preserving S. A partial incidence structure can retain a symmetry even after all five exterior points on its distinguished block have been specified. The proof does not assume a particular section labelling, table of directions or isomorphism type of S.

## The invariant blocks through an exceptional point

Suppose the stabilizer is nontrivial. The [order bound](fixed-points-at-deficit-two.md) makes it a group of order two. Write g for its involution and H for the twelve avoiding points. The [fixed-point restrictions](involutory-gluing.md) give the following facts. The three fixed points of S lie in a common section trisecant L. Exactly one of the three exterior points on L is fixed. This is an exceptional point z, meaning that L is the sole section trisecant through z. There is a second fixed exceptional point w outside L. Its common block with z is disjoint from S.

Every point of the design lies on 13 blocks, since each block through it covers five of its 65 pairs with other points. Exactly eleven blocks through z meet S. Besides L, each of the ten remaining section points supplies a different block meeting S only at that point. Thus precisely two blocks through z are disjoint from S. Call them A and B. One contains w, so g fixes that block setwise and must fix the other one as well.

Any fixed point outside L is on A or B. Otherwise its block with z would be invariant and meet S. An invariant block meeting S in one point contains a fixed section point. An invariant section trisecant likewise contains a fixed section point because its section trace has odd size. That point already shares L with z. Hence the fixed points besides z split into three groups, on L, A and B, of sizes 3, a and b. Each of a and b is one of 1, 3 and 5: a g-invariant six-block has an even number of fixed points and contains z.

## Counting moved points

Join any two fixed points lying in different groups. Their block is invariant, differs from L, A and B, and meets each of these three blocks in at most one point. All fixed points are on those blocks, so the joining block contains at most three fixed points. It contains exactly two by parity. Consequently the 3a + 3b + ab cross-group pairs give that many distinct invariant blocks, each with four moved points.

Every moved point y lies on precisely one invariant block, the block joining y and g(y). Indeed, an invariant block through y must contain g(y), and this pair determines a unique block. The three blocks L, A and B already contain 2, 5−a and 5−b moved points, respectively. There are 66 − (4+a+b) moved points altogether. Therefore

    2 + (5−a) + (5−b) + 4(3a + 3b + ab) ≤ 66 − (4+a+b),
    12(a+b) + 4ab ≤ 50.

The left side is increasing in each variable, and at (1,3) it is 60. The only positive odd possibility is a = b = 1.

There would then be six fixed points and sixty moved points. Apart from L, all invariant blocks containing fixed points have exactly two fixed points. These consist of A and B and the seven cross-group blocks. Together with L they account for 2 + 9·4 = 38 moved points. The remaining 22 moved points must partition into invariant six-blocks containing no fixed points. Six does not divide 22. This contradiction proves the theorem.

Existence of a full design realizing these section parameters, with its required trivial marked stabilizer, remains open.
