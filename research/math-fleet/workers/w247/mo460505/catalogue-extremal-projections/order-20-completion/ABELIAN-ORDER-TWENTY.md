# No 2-(66,6,1) design admits C20

**The Banakh–Hetman–Ravsky example is the only 2-(66,6,1) design up to isomorphism admitting any abelian group of order twenty.** The C10 × C2 case is proved in [FULL-GROUP-CLASSIFICATION.md](FULL-GROUP-CLASSIFICATION.md). This note excludes the other abelian group C20. Consequently no abstract point pencil of a (133,3,13) geometry admits an abelian subgroup of order twenty.

Write G=C20, F its order-five subgroup, K its order-four subgroup and h its unique involution. An F-fiber consists of five points. The arguments in the preceding two notes about fixed points of F, numbers of fixed points of h, and the assignment of exterior fibers to six home points use only commutation of h and F, so they apply here as well.

## An F-fixed singleton

With one F-fixed point, h preserves exactly one of the thirteen F-fibers and fixes its five points separately. That fiber is then stable under K and fixed pointwise by K, which acts by translations commuting with F. K acts freely on the remaining twelve fibers: any nontrivial subgroup of K contains h. Hence G again has three regular orbits A,B,C, a five-point orbit D, and a fixed singleton ∞.

The partition through ∞ again either contains D or splits D across a regular orbit's five K-cosets. In the split case the two cyclic difference classes of D-pairs must occupy K-cosets in the other two regular orbits, as in README.md. Each regular h-pair is already used by one of those short orbits. There are five short orbits and six ordinary representatives; their within- and cross-column counts and hence the three numerical matrices are unchanged. The actual pair differences now use addition modulo 20. Explicitly, the short blocks through ∞ are developed from the four-element K-coset in A plus one D-point, and from one five-element F-coset in each of B,C. The other two short representatives add the two cyclic types of D-pairs to a K-coset of B or C.

Applying the same exhaustive column-assembly algorithm using C20 differences gives 176,48,48 internal baskets in the three columns. For the three matrices the numbers of complete A,B,C trials are respectively 12,464,12,464,15,184; none covers the B,C differences. Thus the split case fails before placing D.

If D itself is the fifth part with ∞, each regular orbit partitions into F-cosets there. Its h-difference pairs must lie on the ten translates of one h-stabilized six-block with one h-pair from each regular orbit. Indeed D-pairs are already covered, and an h-stabilized block cannot have one D-point and five moving regular points. It cannot have a K stabilizer since four does not divide six. This accounts for thirteen ∞-blocks and ten h-blocks. The other 120 blocks form six ordinary G-orbits. Three ordinary representatives contain one D-point and five regular points; the other three contain only regular points.

## Six F-fixed points

The six fixed points form a block P. Each of the twelve exterior fibers has a unique home point on P, with two fibers per home point. The fixed-pair argument in FULL-GROUP-CLASSIFICATION.md shows h cannot preserve an exterior F-fiber. Thus K acts freely on the twelve fibers and the sixty exterior points again form three regular G-orbits A,B,C.

There are twelve home blocks, one for each exterior F-coset, and P itself. Every other block through P has five exterior points and cannot be stabilized by h or F, as in the preceding proof. The remaining sixty blocks meeting P therefore form three full G-orbits. The h-pairs of regular points determine one short orbit of ten six-blocks, each containing one h-pair from each regular orbit. The other sixty blocks lie in three full G-orbits and avoid P.

## Common six-row calculation

In either of the last two cases the regular-pair data are identical. After independent translations of the three regular orbits the h-short block may be normalized to the three pairs {0,10}. In each regular column discard the two internal F-differences and the order-two difference. There are seven internal difference classes left. Between any two columns discard the two short differences 0 and 10; eighteen differences remain.

The six full rows include three rows of size five and three of size six in the regular columns. Mark size-five rows by a fourth bookkeeping entry D=1. Their entries in each regular column sum to five. In the singleton case this counts pairs with the five-point orbit. In the fixed-six case it counts 100 regular-to-P pairs after removing one home incidence from each of the twenty points in the regular column. For column counts x_r we have

    sum_r D_r x_r = 5,    sum_r x_r (5−D_r) = 2·7 + 18 + 18 = 50.

It follows that each column sums to eleven. Enumerating the six-row integer matrices with these requirements produces exactly four sorted matrices, forming two pairs under exchange of B,C. Representatives have rows

    matrix 0             matrix 2
    0 2 3 1              1 1 3 1
    2 2 2 0              1 2 3 0
    2 2 2 0              1 3 1 1
    2 2 2 0              2 3 1 0
    2 3 0 1              3 1 1 1
    3 0 2 1              3 1 2 0

Choose every row subset in a regular column up to translation, keeping every six-row basket whose internal differences realize the seven prescribed classes once. There are respectively 384 or 32 baskets per column. For each pair of columns and baskets, try every relative row shift whose cross differences avoid 0 and 10, and require all eighteen differences to occur once. A common shift by 10 of either column preserves both the short orbit and this mask, so one chosen shift may be restricted to 0 through 9. All A-subset origins can be set to zero by translating each row representative. If one A-entry is empty, set the B-origin there to zero and try all twenty C-origins. Only the regular pair conditions are used in this calculation; the possible size-five row attachments are unrestricted.

For matrix 0 there are 288 A,B placements and 288 A,C placements, but none uses the same A-basket. For matrix 2 there are 1,424 placements on each side and 63,648 joins on a common A-basket. None has the required B,C differences. This eliminates both the singleton-together and fixed-six cases, without restricting any attachment on D or P.

Run `node cyclic20.mjs` and compare its five JSON lines with `cyclic20.jsonl`. The calculation has no time or node cutoffs. The original BHR example is credited in [Banakh, Hetman and Ravsky, §3](https://arxiv.org/html/2507.16009v5#S3).
