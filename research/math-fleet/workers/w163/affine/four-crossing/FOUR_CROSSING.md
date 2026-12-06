# Four crossing columns with conditional row projections

Continuation of TWO_PENCIL.md, using all four columns of a single quotient-edge slice without assuming their independence. This is a research obstruction, not a root proof.

Fix H=span(l,r), quotient 2-space Q, and all lower-rank block states as in the preceding proof. Choose a pair of distinct nonzero quotient points a,b in Q. Each of the four r-groups has a crossing affine plane with the two r-cosets projecting to a,b. Its four cross edges lie in four distinct l-groups. In each l-group, the four edges picked by the four r-groups are exactly the edges between the chosen quotient points in each of its four nonpencil blocks: the l- and r-group intersection is unique. Thus write these sixteen edge bits as a 4x4 matrix whose rows are independently sampled from their respective uniform local completion families. Each column has exactly two complementary forbidden 4-bit patterns, by the previous rectangle identities; those patterns depend only on the fixed lower-rank states and the old template. The columns are NOT assumed independent.

## Exact row-projection bounds

After the local GL(3,2) and Cayley gauge reduction in PENCIL_ENTROPY.md, the pencil direction is 1, its three blocks are (1,2,3), (1,4,5), (1,6,7), and the other blocks are (2,4,6), (2,5,7), (3,4,7), (3,5,6). Each of the three possible pairs of nonzero quotient points picks the same one of the three lexicographically listed edges from each of the latter four blocks. Gauge changes only toggle individual bits, so bounds uniform in values, subsets, and coordinates transfer to arbitrary local types. GL permutes blocks and the three pairs. All 343 nonempty keys for each representative t=0,1,8 are included.

For a uniform row completion, the exact minimum probability of either value of a selected bit, conditional on any prescribed values of j other bits in the same four-edge slice (and positive conditioning probability), is

  j=0: 127/448
  j=1: 4/33
  j=2: 2/23
  j=3: 0.

In particular, all partial assignments of up to three bits occur. The fourth conditional bound cannot be extended by wishful independence: 24,720 of the 197,568 positive-conditioning tests at j=3 have a zero outcome. Of the 3,087 nonempty slice distributions, 3,081 omit two of sixteen assignments, and six omit THREE, not just the complementary pair forbidden by the associated plane. Example t=1, key=224, slice edge index 0, omits states 0,5,10. Every positive full slice probability is >=1/484. Every prescribed bit value leaves at least six of the eight remaining 3-bit strings possible.

These are exact finite calculations, independently certified by the two methods in audit.js: exhaustive graph enumeration (2,097,152 graphs), and inclusion-exclusion over the 14 forbidden planes. For the latter, eliminate the twelve unknown edge variables; reduce the four selected edge forms modulo the resulting basis, keeping their requested values as four symbolic tags. A consistent projection of rank q contributes signed 2^(12-rank-q) to every compatible key/slice state. Compare all 73,728 entries against enumeration, including zeros. No floating-point probability comparisons are used in the audit.

## Sequential three-column penalty

Let E_j denote the forbidden event in column j. Set A_0=127/448, A_1=4/33, A_2=2/23 and e_j=2 A_j^2(1-A_j)^2. Conditional on the ACTUAL values of the first j columns, the four row samples remain independent: the conditioning is the intersection of four separate row events. For j=0,1,2, the probability of the next column matching either forbidden pattern is at least e_j by the exact row marginals and AM-GM, uniformly for each realizable conditioning. Averaging over the previous columns restricted to their safe values gives

  P(no E_1,E_2,E_3) <= product_{j=0}^2 (1-e_j).

No claim of independence between E_j is required.

## Fourth column, including forced conditional bits

For each of the two forbidden fourth-column vectors, prescribe its four bits. In each row at least six prefixes of length three remain possible. Write S_i for these subsets of F_2^3. For every earlier column, its forbidden pair prescribes a fixed XOR between the bits of rows 0 and 1. Let d be the bitwise complement of those three prescribed XORs. If row 1's prefix equals row 0's prefix + d, then all three previous columns are safe, regardless of rows 2 and 3. Since |S_0 intersect (S_1+d)| >=6+6-8=4, there are at least four such prefix pairs. Rows 2 and 3 each have at least six choices, yielding >=144 distinct full 4x4 matrices for each forbidden fourth-column vector. The two sets are disjoint. Every such matrix has probability >=(1/484)^4, by independence of whole rows. All are in E_4 minus the earlier events, so

  P(no E_1,E_2,E_3,E_4) <= F := product_{j=0}^2(1-e_j) - 288/484^4
                             = approximately 0.8853597297706364.

Consequently each nonempty quotient fiber incurs at least 11.464027% loss relative to the independent row product; if a row has no completions the conclusion is trivial. This improves the old one-crossing bound 1-85698/1048576. It is still a relaxation: it uses only a single one-of-three quotient-edge slice, not all 12 crossing planes or the third parallel class.

## Entropy consequence

Replace the old factor 1-e by F in section 3 of TWO_PENCIL.md. The geometry, flag averaging, deviation bound and lower-block entropy terms are unchanged. With B=(N-1)(N-2)/6, p_H=3(N-2)/2-2, q_H=(B-p_H)/16 and all logs base two,

  h <= max{ B(log2 5+1/5),
              p_H log2 7 + 4q_H[log2 1257 - (3/5)log2(6/5)] + q_H log2 F }.

The universal asymptotic deficit per normalized edge is therefore at least

  1 - max{(log2 5+1/5)/3, (log2 1257-(3/5)log2(6/5))/12 + log2 F/48}
    = approximately 0.158830649514146 bits.

The exact expressions govern; numerical values are explanatory only. This is stronger than 0.1577336113. The full analytic theorem is not kernel-formalized, and this bound cannot exclude all low-entropy constructions. Next: use the joint distribution across the three distinct quotient-edge slices without multiplying their probabilities; the explicit third-bit forced cases identify why direct conditioning on arbitrary full previous slices can fail. The root remains open. No stock root checker or upstream claim.

Standard AM-GM, elementary set intersection, and the prior worker geometry are used. No external originality claim.
