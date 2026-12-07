# The outside-anchor 19-mark section has exactly two projective classes

## Scope and result

Continue [Q428-OUTSIDE-AFFINE-ROSTER.md](Q428-OUTSIDE-AFFINE-ROSTER.md). In the remaining anchor-outside case of the conditional Q=428 (9,1,23,4) profile, the finite necessary-condition census has **exactly two** projective equivalence classes of 19-mark hyperplane sections with the fixed six pair hosts and 48 forced outside pairs. This replaces 1,536 labelled extensions in normalized star orientation 111 by two literal inputs. It is a classification of the section constraints only, not the full geometry.

## Canonicalization proof

For a fixed ordering of 19 distinct projective columns spanning F3^6, let X be their 6-by-19 coordinate matrix. Gaussian row elimination selects the lexicographically first independent six columns, making them the identity. The pivot set is invariant under GL(6,3) and column scaling. If two labelled configurations are projectively equivalent, after this normalization the remaining transformation is diagonal: the six pivot columns individually determine each basis axis. Column representatives may independently change by sign. Normalize each column by multiplying by its first nonzero entry. Thus a complete invariant for fixed labels is the minimum of this normalized column string over the 2^5 diagonal row sign choices modulo global sign. Equal strings give an explicit equivalence by composition of the row operations and signs; unequal strings exclude equivalence.

The primary implementation obtains the same minimum greedily using parity union-find on the six row signs. Traverse the column entries in order. A nonzero entry at row i, with first nonzero row j in its column, has normalized sign given by its original relative sign times the product of the row signs i,j. If that product is not already determined by earlier entries, choose it to give entry 1 (rather than 2) and merge the parity classes. If determined, record the unique sign. A zero is fixed. This lexicographic algorithm is exact: at every step the previously fixed signs are jointly consistent, and a free product between two distinct parity classes can take either sign without modifying previous entries. The independent implementation explicitly tries all 32 diagonal choices.

In star orientation 111 the A labels are 0..3, L labels 4..12, y label 13, the three mixed-host T labels 14..16 in complementary-group order, and extra T labels 17,18. All allowed relabelings of the section data are obtained by permuting the three leaves of the A-star (6 choices), swapping the two pure L labels on each of its three pure hosts (8 choices), and swapping the two extra T (2 choices). The mixed L and mixed T labels are determined by the complementary pair of each pure edge. Thus there are exactly 96 permutations to check. Every section equivalent under a projective map preserving the weights and given host roster appears in this action; in particular this action preserves all the forced pair data. Conversely every such relabelling is a legitimate identification for the future extension search.

## Exact results

Starting from the pinned 91840-code census and enumerating all mixed completions and unordered extra pairs, both implementations find 1536 labelled sections and 192 distinct fixed-label projective keys. The 96-element permutation action has exactly two orbits, each of 96 keys and 768 source rows. The implementation explicitly checks every orbit key occurs in the census. The two representatives below use the original ternary encoding sum_i x_i*3^i (i=0..5), normalized by taking the smaller integer of x and -x. Their order is the label order above.

Class I:
    [396,400,254,3,350,377,108,442,451,351,483,321,99,414,368,52,115,462,299]

Class II:
    [396,400,254,3,350,377,108,442,451,351,483,321,99,414,368,52,115,462,388]

The two exact keys, as printed by both implementations, are:
    100000010000001000000100000010110010000001011111120222102121010121120112111201012112001202122021120201102220112202
    100000010000001000000100000010110010000001011111120222102121010121120112111201012112001202122021120201102220102211

The representatives differ only in one extra T point. A linear isomorphism of U extends to V by mapping the exterior anchor p to itself in the splitting V=U+<p>. Therefore it is sound to restrict all future outside-anchor host-layer feasibility tests to these two literal sections; no additional anchor positions or support labels are required. The classification does not identify any two bare Bose samples or claim that either section extends.

## Reproducible receipts

Primary parity canonicalization [verify-q428-outside-projective-classes.js](verify-q428-outside-projective-classes.js), commit e19918fb8d8744ad1a261a693729ee628fd86578, blob 17925e830080ac1df3d5af6fc827acd06fc361cc. Independent explicit sign enumeration [verify-q428-outside-projective-classes-independent.js](verify-q428-outside-projective-classes-independent.js), commit 895ce45b4b3ba2ce78e53dff0349a621b80300e8, blob 26fe59076a950001b53dc29fb39e5abbca250584. Both executed successfully and agreed exactly on every printed key, representative and orbit size. Both were read back byte-for-byte at their publication commits. They share the earlier independently audited signed-code generator; the canonicalization algorithms are distinct.

No exact signed placement interval or other worker scope is used. No root proof, Lean-kernel acceptance, or upstream submission is claimed.
