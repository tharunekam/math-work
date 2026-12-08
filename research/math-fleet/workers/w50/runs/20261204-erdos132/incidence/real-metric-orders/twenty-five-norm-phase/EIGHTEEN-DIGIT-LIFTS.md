# Eighteen distinct five-adic digits require ten true distances

Every equilateral-free set of eighteen distinct digits in the stable F₂₅ chart of README.md determines at least ten true distances. Absolute ramification is unrestricted. **In a putative one-rare configuration of any size, the deepest grade consequently contains only the physical diameter.** The first higher grade carrying non-diameter distances is the remaining case.

## From nine true hues to lift constraints

Sixteen digits already require nine lengths by SIXTEEN-DIGIT-LIFTS.md. A bank containing only one true length would force a physical equilateral triangle on the eighteen digits. Thus if there are at most nine lengths the bank sizes are exactly 3,2,2,2. Choose a physical edge of the three-hue bank as the normalizing difference, so its endpoints are 0 and 1 and the triple bank has norm one. The two coordinate reductions proved in SEVENTEEN-DIGIT-LIFTS.md apply without change. The full code palettes have three slots at norm one including normalized code 1, and two slots at each of the remaining norms. There are 6·10³=6,000 such palettes.

| Chart | Full search nodes | Full palettes admitting eighteen sites | Refinement | Refinement nodes | Survivors |
|---|---:|---:|---|---:|---:|
| At scale 5 | 110,215 | 26 | 2,496 choices of observed slots and uniquely identified hues | 10,094 | 0 |
| First nonzero correction below scale 5 | 639,315 | 24 | Nonaffinity in each of the 24 full palettes | 49,072 | 0 |

At scale five, enumerate every possible nonempty subset of the slots in each bank, retaining 1. Both observed codes in a two-hue bank with two distinct codes each determine a unique true hue. For the three-hue bank, three observed codes are all uniquely identified, two observed codes contain at least one uniquely identified hue, and a single observed code needs no monochromatic triangle test. With two observed codes the search tries both choices of which is unique. A monochromatic code triangle is forbidden only for a code so identified. Every physical configuration passes at least one of these tests, while the search finds none. The broad positive control verifies the distances between each pair of the eighteen returned points for every surviving full palette.

In the tangent chart every admissible correction is affine of the form (u,v)=y(c,d) on the support. The anchored nonaffine search is identical to the one in SEVENTEEN-DIGIT-LIFTS.md. Since |S|=18>25/2, every residue difference occurs. For each nonzero slope pair (c,d), the tangent variation of difference (x,y) is 2xyc+4y²d. Of the 24 nonzero pairs, twelve give at most two codes in each of norms 2,3,4. In all twelve cases each of these three norms has exactly two codes. Each code in these norms therefore determines its true physical length. No such uniqueness is assumed at norm one.

## A connected set of increments suffices

Take a nonzero step a of nonsquare norm. Write Sₐ={x : x,x+a∈S}. Connect x,y in Sₐ when the displacement b=y−x has norm different from one and is not parallel to a. Equal residues of sides of the (a,b)-parallelogram give equal true opposite side lengths on both sides: both directions are among the three identified norm banks. The independent physical diagonals then force equal directed increments P(x+a)−P(x)=P(y+a)−P(y), as in SEVENTEEN-DIGIT-LIFTS.md. Thus a connected graph gives one common physical increment d(a). Exactly the same argument works for 2a, which is also of nonsquare norm and has the same parallel line.

Enumerating all seven missing digits up to translation of one missing digit to zero gives C(24,6)=134,596 labeled complements. For every one of them the graphs on Sₐ and S₂ₐ are both connected already for a=j, the code 5 in x+5y coordinates. Both graph masks and their breadth-first reachability are computed from the actual subset. The test allows two additional nonsquare lines, but every complement passes the first. This establishes simultaneous common physical increments in directions a and 2a without any uniqueness assumption for the omitted norm.

One of the five lines parallel to a has at least four occupied sites. On that line there is a three-term progression of step a and another of step 2a. They imply d(2a)=2d(a) and d(4a)=2d(2a), with the increment at 4a=−a defined by the reverse of an a-edge. Hence 5d(a)=0. The characteristic-zero physical plane gives d(a)=0, impossible for two different digits. This eliminates the tangent chart and finishes the assertion.

If a deepest grade had a non-diameter length, the calculation in README.md forces k=8 or k=9, counting the diameter, and some deepest parent must have ≥2k distinct digits. The sixteen- and eighteen-digit exclusions rule out both possibilities. Run `node eighteen-digit-nine-lifts.mjs` beside seventeen-digit-lifts.mjs for the full check. These field-class results and their exact finite calculations are conventional proof evidence. The unrestricted canonical theorem and the remaining grade above old diameter pairs are open.
