# Translation-invariant 72-block systems for the five mixed abelian groups of order 32

Consider a four-uniform linear packing on 32 marks in which each mark is contained in nine of the 72 blocks. Require a chosen abelian group G of order 32 to act regularly on the marks by translations. Of the five abelian group types besides the cyclic and elementary abelian groups, three admit packings. They give 21 classes in total for the specified group actions. The classification counts block systems up to automorphisms of the indicated group. A packing can acquire additional symmetries when the chosen action is forgotten.

| G | Size of Aut(G) | Subgroups of order 4 | Individually linear full block orbits | Labelled block systems | Aut(G) classes |
|---|---:|---:|---:|---:|---:|
| C16 × C2 | 32 | 3 | 288 | 288 | 10 |
| C8 × C4 | 128 | 7 | 340 | 560 | 8 |
| C8 × C2 × C2 | 384 | 11 | 48 | 0 | 0 |
| C4 × C4 × C2 | 1,536 | 19 | 80 | 448 | 3 |
| C4 × C2 × C2 × C2 | 21,504 | 43 | 0 | 0 | 0 |

All 1,296 surviving labelled systems have one orbit consisting of the eight cosets of a four-element subgroup and two full 32-block orbits. A geometric realization is an additional question.

## Exhaustive counting

The translation stabilizer acts freely on the four elements of any block. Thus each block orbit has length 8, 16, or 32. The eight-block orbits are exactly the cosets of four-element subgroups. In a length-16 orbit every block contains two pairs at the same nonzero stabilizing involution, yielding 32 occurrences among only 16 unordered pairs at that difference. Such an orbit violates linearity.

A full orbit has no repeated unordered pair precisely when its base block has twelve different nonzero directed differences. This condition excludes nonzero involutory differences. For two full orbits the difference supports must be disjoint. For a subgroup coset orbit the support to avoid is the set of its three nonzero subgroup elements. Thus the numbers of subgroup orbits and full orbits must be (1,2), (5,1), or (9,0). Exhaustive selection of compatible supports gives the table. Only C4 × C2³ has any selection of five compatible subgroup orbits: it has 504, and no individual full orbit. No group in the table has nine compatible subgroups.

One Python calculation selects orbit bases using differences and applies all group automorphisms to each candidate. It generates automorphisms as image tuples of the cyclic basis satisfying the order constraints and inducing an invertible map on G/2G. Such a tuple induces a surjection, since its image K satisfies K+2G=G and G has bounded two-power exponent. The independent Node calculation partitions all 35,960 four-subsets of each group into literal translates, tests compatibility on 496-bit sets of actual marked pairs, and exhaustively regenerates every labelled system. It independently generates each automorphism group from coordinate unit operations, allowable transvections, and equal-factor swaps, and verifies the complete orbit of each supplied representative. It checked 179,800 group-specific four-subsets and all 1,296 surviving designs.

## Direct obstructions for the two empty groups

For C8 × C2², let H=G[2], of order eight. Were there two compatible full orbits, their twelve directed differences apiece would partition all 24 elements of G outside H. For each of the two coordinate sign characters on the elementary factors, and also for their product, the character sums over G and over H are both zero. Consequently for each such character χ the two base blocks satisfy

\[
\left(\sum_{b\in B_1}\chi(b)\right)^2+
\left(\sum_{b\in B_2}\chi(b)\right)^2=8+\sum_{g\notin H}\chi(g)=8.
\]

Both inner sums are even, hence both have absolute value 2. On each block the number of negative signs is therefore odd for each of the three characters. But the negative-count parity for the product is the sum modulo two of the two coordinate parities, giving a contradiction. Among subgroup orbits there can be at most one cyclic four-subgroup, since each contains (4,0,0), and at most one elementary four-subgroup, since any two binary two-spaces in the three-dimensional H meet nontrivially. This excludes the other two orbit profiles as well.

For C4 × C2³, H=G[2] has index two. Any four points have two in the same H-coset and hence a nonzero involutory difference. Thus there is no full block orbit. At most one cyclic four-subgroup can occur because all share their double, while at most five mutually disjoint elementary four-subgroups fit in the fifteen nonzero elements of H. Nine subgroup coset orbits are therefore impossible.

## Representatives and independent replay

The representative files classes-*.json use mixed-radix coordinates with the first cyclic factor least significant. For example, C16 × C2 uses x+16y. The first C16 × C2 representative contains the cosets of {0,4,8,12} and all translates of {0,1,3,22} and {0,5,17,23}. All 21 systems have also been developed in representative-blocks.json. Each has exactly 72 sorted blocks, 432 distinct pairs, and degree nine at every point.

Run the following in this directory to regenerate the packet.

```sh
python count.py
python classify.py
python develop.py
node verify_literal.mjs
```
