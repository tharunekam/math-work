# Spatial symmetries of the 218-site P110 board

A color-preserving change of coordinates that carries every forbidden three-term red progression onto a forbidden three-term red progression must be the identity or the reversal (x ↦ 217−x). This holds even if the map is allowed to permute the three elements of each progression. It gives an exhaustive test for reusing a whole-board proof by such a change of coordinates.

## Proof

Write the sites as the integers from 0 through 217. A site x is the left endpoint of ⌊(217−x)/2⌋ red triples, the right endpoint of ⌊x/2⌋, and the middle of min(x,217−x). Since 217 is odd, its degree is 108+min(x,217−x). Consequently a bijection preserving all red triples maps each site x to x or 217−x. Bijection on the sites and finiteness together imply that its induced map on the set of triples is also onto.

Compose with the reversal if necessary to fix 0. The image of {0,1,2} now contains 0, a member of {1,216}, and a member of {2,215}. Of the four possibilities, only {0,1,2} is an arithmetic progression. Thus 1 and 2 are fixed individually. If sites through j are fixed, where 2 ≤ j ≤ 216, the image of {j−1,j,j+1} is a progression containing j−1 and j. Its third site is either j−2 or j+1, since two consecutive integers have no integer midpoint. Injectivity rules out j−2. Induction therefore fixes all 218 sites. Reversal preserves all progressions of either length, so the full board indeed has exactly two spatial symmetries.

## Original hypotheses tested

The input binds 127 indexed proof names and blob IDs to the original text of their registered prerequisite hypotheses at canonical commit `a9c0bd3479978248408e29ca285b6660e625b0ee`. The index changed while it was being read. The result applies to the 127 listed names. It covers 57 distinct prerequisite blobs.

P110 fixes red at 108 and 110 and blue at 97, 103, 109 and 217. For the 125 ordinary coloring statements, the replay extracts unconditional color requirements and the explicit blue open intervals. For a prefix statement whose conclusion supplies the missing earlier terms of a progression ending at 217, it uses the corresponding endpoint color when embedding the prefix argument in the full board. The result names an incompatible site in each orientation, with both required colors independently recorded. The two remaining statements concern a palindromic coloring on 201 or 206 sites and a finite-set hitting problem, respectively.

Run `node verify.cjs` from this directory. It recreates all 11,772 red triples, derives the degree and adjacent-site constraints, parses the actual registered coloring premises, and compares the complete witness list to the archived result. The proof above supplies the mathematical conclusion about spatial symmetries. The coordinate test leaves open arguments that combine several donor statements, use an implication specific to one subcase, or otherwise change the hypotheses.

An optional second pass, `node verify.cjs --upstream /path/to/upstream`, verifies all named prerequisite paths and literal hypothesis bodies against a Git checkout containing the canonical pin. Original canonical sources can also be retrieved as `git show a9c0bd3479978248408e29ca285b6660e625b0ee:<prerequisite>` in the upstream repository. Each input row contains the exact prerequisite path, Git blob, hypothesis number and unabridged extracted hypothesis text.
