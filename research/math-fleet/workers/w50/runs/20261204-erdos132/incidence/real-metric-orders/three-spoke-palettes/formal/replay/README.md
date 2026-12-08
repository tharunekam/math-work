# Exact three-spoke arithmetic and the four-child frequency certificate

The normalized internal squared lengths are 1 and 3. An anchor triangle has at least one edge of squared length 1. Six distinct outsiders meet the other three children. Same-child outsider pairs have squared length 1 or 3. Cross-child pairs, including every anchor spoke, draw from three unknown squared levels. Under these hypotheses the increasing cross palette is either (1/4, 3/4, 7/4) or ((2−√3)/2, 1/2, (2+√3)/2). This proof uses three anchor shapes and no classification of planar five-distance sets.

Write the three levels as l, l+B, l+B·t with B>0 and t>1. Subtraction of the anchor circle equations gives a Gram-frame profile for each of 27 triples of spoke labels. Two outsiders in one child provide a positive-square equation B²E = aΔ, where a is 1 or 3 and Δ is the anchor Gram determinant. Necessarily E>0. Each possible base yields a univariate polynomial system after removal of the undetermined sign. The necessary graph sieve retains the base, four common neighbours, a triangle among those neighbours and an external triangle somewhere in the eligible profiles.

Run `node symbolic.mjs` and `node positive.mjs` from this directory. Both computations also passed in V8 with the included arithmetic functions. The symbolic script reads all 678 suggestions directly from `../ThreeSpokeSplitTable.lean`, checks their indexing and multiplies each pair of factors back together. It uses all 678. There are 2,106 initial base cases and 18 identically zero separations. The remaining 2,088 produce 43,096 distinct nonzero seeds counted per base, including constant seeds. There were 221,004 distinct exact fraction-free common-root computations. The longest used 10 of 24 allowed steps and the deepest split used 3 of 6 levels. Five remaining polynomials give the six ratios 2, 3, 3/2, 4 and 3±√3.

The positive replayer evaluates all 12,636 combinations. For C+B·D=0 it checks E·C²=w·D² and C·D≤0, with w=aΔ. The comparisons take place in ℚ(√3) without field inversion and without any preliminary truncation on the physical levels. Nonpositive E removes 144 rows, and the signed graph test excludes 12,477 more. Of the surviving 15 rows, 12 give the rational palette and three give the quadratic palette.

For a supplementary classification, every signed survivor is expanded to all compatible subsets with 6–9 outsiders, retaining both base vertices and exactly three external children of size at most three. The internal relation determines the groups because the two palettes are disjoint. Every candidate pair is tested again. The only resulting profiles all have nine sites. Entries below are unordered edge counts. Repeated rooted descriptions appear in the machine receipt and carry no geometric multiplicity assertion.

| Palette | Child sizes | Low, middle, high | Internal 1, 3 |
|---|---|---|---|
| Rational | 1, 2, 3, 3 | 16, 9, 4 | 7, 0 |
| Rational | 2, 2, 2, 3 | 15, 9, 6 | 6, 0 |
| Rational | 2, 2, 2, 3 | 14, 8, 8 | 5, 1 |
| Quadratic | 2, 2, 2, 3 | 6, 18, 6 | 6, 0 |

The rich-cell Lean consumer selects the nine sites from a local strict cross-frequency surplus, uses an actual disjoint diameter edge to exclude a three-diameter anchor triangle, and applies the rational or quadratic cellwise incidence bound. The selected radius has normalized square below 1. The diameter at level 3 supplies a second distinct canonical rare distance. The original OMA statement credits @YourFriendPollux.

The complete stock numerical producer was launched on `503839f7e9f6e21c3e974ed40c065cb310a3411b` in [run 47949202028](https://github.com/tharunekam/math-work/actions/runs/47949202028). The source for the canonical rich-cell statement is `6295cf49ebef41c0566c2161e79706abc6a4933b`. Its independent conditional checker is `aeba871ded215d9c490e16e9c4ab702af4b9fdfc` and prints both numerical premises. The executable arithmetic results in `exact-results.json` are independent of the pending Lean verdict. The four-profile census is an additional executable result.
